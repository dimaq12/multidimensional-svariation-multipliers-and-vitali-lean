import MultidimSVariation.HardyKrause

/-!
# R-boundedness of the range

If `X` has cotype `q`, `Y` has type `t` and `1/r = 1/t - 1/q`, then every operator-valued function
of finite Hardy-Krause `s`-variation norm with `s < r` has R-bounded range.  All random sums are
taken over finitely many signs, and all moments are second moments.
-/

open scoped BigOperators ENNReal

namespace MultidimSVariation

section signs

variable {κ E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E]

/-- The second moment norm `(𝔼 ‖∑ ε_k x_k‖ ^ 2) ^ (1/2)`, the mean being taken over all choices of
signs. -/
noncomputable def signNorm (x : κ → E) : ℝ :=
  ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, ‖∑ k, ε k • x k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

theorem signNorm_nonneg (x : κ → E) : 0 ≤ signNorm x := by unfold signNorm; positivity

theorem signNorm_rpow (x : κ → E) : signNorm x ^ (2 : ℝ) =
    (Fintype.card (κ → ℤˣ) : ℝ)⁻¹ * ∑ ε : κ → ℤˣ, ‖∑ k, ε k • x k‖ ^ (2 : ℝ) := by
  rw [signNorm, ← Real.rpow_mul (by positivity)]; norm_num

/-- `E` has type `t` with constant `C`. -/
def HasType (t C : ℝ) (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (N : ℕ) (x : Fin N → E), signNorm x ≤ C * (∑ k, ‖x k‖ ^ t) ^ (1 / t)

/-- `E` has cotype `q` with constant `C`. -/
def HasCotype (q C : ℝ) (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (N : ℕ) (x : Fin N → E), (∑ k, ‖x k‖ ^ q) ^ (1 / q) ≤ C * signNorm x

/-- Grouping of a random sum: independent signs can be inserted on the blocks `{l = m}`. -/
theorem signNorm_blocks {N M : ℕ} (l : Fin N → Fin M) (x : Fin N → E) :
    signNorm x ^ (2 : ℝ) = (Fintype.card (Fin N → ℤˣ) : ℝ)⁻¹ * ∑ ε : Fin N → ℤˣ,
      signNorm (fun m => ∑ n with l n = m, ε n • x n) ^ (2 : ℝ) := by
  simp_rw [signNorm_rpow]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∀ δ : Fin M → ℤˣ, ∑ ε : Fin N → ℤˣ,
      ‖∑ m, δ m • ∑ n with l n = m, ε n • x n‖ ^ (2 : ℝ) =
      ∑ ε : Fin N → ℤˣ, ‖∑ n, ε n • x n‖ ^ (2 : ℝ) := by
    intro δ
    rw [← Equiv.sum_comp (Equiv.mulLeft (fun n => δ (l n)))
      (fun ε : Fin N → ℤˣ => ‖∑ n, ε n • x n‖ ^ (2 : ℝ))]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 2
    rw [← Finset.sum_fiberwise Finset.univ l]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    simp [Equiv.coe_mulLeft, Pi.mul_apply, hn, mul_smul]
  rw [Finset.sum_congr rfl fun δ _ => h δ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem signNorm_sum_le {γ : Type*} (u : Finset γ) (g : γ → κ → E) :
    signNorm (fun k => ∑ c ∈ u, g c k) ≤ ∑ c ∈ u, signNorm (g c) := by
  have h : ∀ x : κ → E, signNorm x = ((Fintype.card (κ → ℤˣ) : ℝ)⁻¹) ^ (1 / 2 : ℝ) *
      (∑ ε : κ → ℤˣ, ‖∑ k, ε k • x k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun x => by
    rw [signNorm, Real.mul_rpow (by positivity) (by positivity)]
  simp_rw [h]
  rw [← Finset.mul_sum]
  gcongr
  refine le_trans (le_of_eq ?_) (lp_sum_le (s := 2) (by norm_num) Finset.univ u
    fun c (ε : κ → ℤˣ) => ∑ k, ε k • g c k)
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.smul_sum]

theorem signNorm_smul [NormedSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (x : κ → E) :
    signNorm (fun k => c • x k) = c * signNorm x := by
  have : ∀ ε : κ → ℤˣ, ‖∑ k, ε k • c • x k‖ ^ (2 : ℝ) =
      c ^ (2 : ℝ) * ‖∑ k, ε k • x k‖ ^ (2 : ℝ) := fun ε => by
    rw [← Real.mul_rpow hc (norm_nonneg _)]
    congr 1
    rw [← Real.norm_of_nonneg hc, ← norm_smul, Finset.smul_sum, Real.norm_of_nonneg hc]
    congr 1
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  rw [signNorm, signNorm]
  simp_rw [this]
  rw [← Finset.mul_sum, mul_left_comm, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hc]
  norm_num

end signs

/-- Hölder's inequality with three exponents, for finite sums. -/
theorem holder_three {κ : Type*} {t q r : ℝ} (ht : 0 < t) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / r = 1 / t - 1 / q) (J : Finset κ) (a b : κ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) :
    (∑ k ∈ J, (a k * b k) ^ t) ^ (1 / t) ≤
      (∑ k ∈ J, a k ^ r) ^ (1 / r) * (∑ k ∈ J, b k ^ q) ^ (1 / q) := by
  have hpq : (r / t).HolderConjugate (q / t) := by
    refine Real.holderConjugate_iff.2 ⟨?_, ?_⟩
    · rw [lt_div_iff₀ ht, one_mul]
      have : 1 / r < 1 / t := by rw [h]; have : 0 < 1 / q := by positivity
                                 linarith
      exact (one_div_lt_one_div hr ht).1 this
    · have : t * (1 / r + 1 / q) = 1 := by rw [h]; field_simp; ring
      calc (r / t)⁻¹ + (q / t)⁻¹ = t * (1 / r + 1 / q) := by field_simp
        _ = 1 := this
  have h1 := Real.inner_le_Lp_mul_Lq_of_nonneg J hpq (f := fun k => a k ^ t)
    (g := fun k => b k ^ t) (fun k _ => Real.rpow_nonneg (ha k) _)
    (fun k _ => Real.rpow_nonneg (hb k) _)
  have e1 : ∀ k, (a k ^ t) ^ (r / t) = a k ^ r := fun k => by
    rw [← Real.rpow_mul (ha k), mul_div_cancel₀ _ ht.ne']
  have e2 : ∀ k, (b k ^ t) ^ (q / t) = b k ^ q := fun k => by
    rw [← Real.rpow_mul (hb k), mul_div_cancel₀ _ ht.ne']
  simp_rw [e1, e2] at h1
  have hA : 0 ≤ ∑ k ∈ J, a k ^ r := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha k) _
  have hB : 0 ≤ ∑ k ∈ J, b k ^ q := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hb k) _
  have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => by
    have := ha k; have := hb k; positivity) h1 (show 0 ≤ 1 / t by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hA, ← Real.rpow_mul hB] at h2
  have e3 : 1 / (r / t) * (1 / t) = 1 / r := by field_simp
  have e4 : 1 / (q / t) * (1 / t) = 1 / q := by field_simp
  rw [e3, e4] at h2
  simpa only [Real.mul_rpow (ha _) (hb _)] using h2

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A set of bounded operators is R-bounded with constant `C`. -/
def RBounded (𝒯 : Set (X →L[ℝ] Y)) (C : ℝ) : Prop :=
  ∀ (N : ℕ) (T : Fin N → X →L[ℝ] Y) (x : Fin N → X), (∀ n, T n ∈ 𝒯) →
    signNorm (fun n => T n (x n)) ≤ C * signNorm x

/-- A family of operators with finitely many different members is R-bounded, with the `ℓ^r`-norm of
the norms of the members as constant. -/
theorem signNorm_label_le {t q r Ct Cq : ℝ} (ht : 0 < t) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / r = 1 / t - 1 / q) (hCt : 0 ≤ Ct) (hY : HasType t Ct Y) (hCq : 0 ≤ Cq)
    (hX : HasCotype q Cq X) {N M : ℕ} (l : Fin N → Fin M) (c : Fin M → X →L[ℝ] Y)
    (x : Fin N → X) :
    signNorm (fun n => c (l n) (x n)) ≤
      Ct * Cq * (∑ m, ‖c m‖ ^ r) ^ (1 / r) * signNorm x := by
  set A := (∑ m, ‖c m‖ ^ r) ^ (1 / r) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : ∀ ε : Fin N → ℤˣ, signNorm (fun m => ∑ n with l n = m, ε n • c (l n) (x n)) ≤
      Ct * Cq * A * signNorm (fun m => ∑ n with l n = m, ε n • x n) := by
    intro ε
    have e1 : ∀ m, ∑ n with l n = m, ε n • c (l n) (x n) =
        c m (∑ n with l n = m, ε n • x n) := by
      intro m
      rw [map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      rw [hn, Units.smul_def, Units.smul_def, map_zsmul]
    simp_rw [e1]
    set S : Fin M → X := fun m => ∑ n with l n = m, ε n • x n
    calc _ ≤ Ct * (∑ m, ‖c m (S m)‖ ^ t) ^ (1 / t) := hY M _
      _ ≤ Ct * (∑ m, (‖c m‖ * ‖S m‖) ^ t) ^ (1 / t) := by
          gcongr with m _; exact (c m).le_opNorm _
      _ ≤ Ct * (A * (∑ m, ‖S m‖ ^ q) ^ (1 / q)) := by
          gcongr
          exact holder_three ht hq hr h _ _ _ (fun _ => norm_nonneg _) fun _ => norm_nonneg _
      _ ≤ Ct * (A * (Cq * signNorm S)) := by gcongr; exact hX M S
      _ = _ := by ring
  have h0 : 0 ≤ Ct * Cq * A := by positivity
  rw [← Real.rpow_le_rpow_iff (signNorm_nonneg _) (mul_nonneg h0 (signNorm_nonneg _))
    (show (0 : ℝ) < 2 by norm_num), Real.mul_rpow h0 (signNorm_nonneg _), signNorm_blocks l,
    signNorm_blocks l x, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ε _ => ?_
  rw [← Real.mul_rpow h0 (signNorm_nonneg _)]
  exact Real.rpow_le_rpow (signNorm_nonneg _) (key ε) (by norm_num)

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-- The range of an operator-valued grid atom is R-bounded. -/
theorem IsGridAtom.rBounded {t q r Ct Cq : ℝ} (ht : 0 < t) (hq : 0 < q) (hr : 0 < r)
    (h : 1 / r = 1 / t - 1 / q) (hCt : 0 ≤ Ct) (hY : HasType t Ct Y) (hCq : 0 ≤ Cq)
    (hX : HasCotype q Cq X) {a : (ι → β) → X →L[ℝ] Y} (ha : IsGridAtom r a) :
    RBounded (Set.range a) (Ct * Cq) := by
  intro N T x hT
  obtain ⟨M, φ, c, _, h2, h3, h4⟩ := ha
  choose ξ hξ using hT
  set P := Fintype.piFinset fun _ : ι => Finset.range M with hP
  have hmem : ∀ n, (fun i => φ i (ξ n i)) ∈ P := fun n =>
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (h2 i _)
  let e := P.equivFin
  have h5 := signNorm_label_le ht hq hr h hCt hY hCq hX (fun n => e ⟨_, hmem n⟩)
    (fun m => c (e.symm m)) x
  have h6 : ∀ n, c (e.symm (e ⟨_, hmem n⟩)) = T n := fun n => by
    rw [Equiv.symm_apply_apply, ← h4, hξ]
  simp_rw [h6] at h5
  refine h5.trans ?_
  have h7 : ∑ m, ‖c (e.symm m)‖ ^ r ≤ 1 := by
    rw [Equiv.sum_comp e.symm (fun k : P => ‖c k‖ ^ r), Finset.sum_coe_sort P fun k => ‖c k‖ ^ r]
    exact h3
  have h8 := Real.rpow_le_one (by positivity) h7 (show 0 ≤ 1 / r by positivity)
  have := signNorm_nonneg x
  calc _ ≤ Ct * Cq * 1 * signNorm x := by gcongr
    _ = _ := by ring

/-- **R-boundedness of the range.** Let `X` have cotype `q`, let `Y` have type `t`, let
`1/r = 1/t - 1/q` and `1 ≤ s < r`.  Every function of `d` variables with values in the bounded
operators from `X` to `Y` whose Hardy-Krause `s`-variation norm is finite has R-bounded range. -/
theorem rBounded_range_of_hardyKrause (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {s r : ℝ} (hs : 1 ≤ s) (hsr : s < r) : ∃ C : ℝ, 0 < C ∧
    ∀ (β X Y : Type*) [LinearOrder β] [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t q Ct Cq : ℝ), 0 < t → 0 < q →
      1 / r = 1 / t - 1 / q → 0 ≤ Ct → HasType t Ct Y → 0 ≤ Cq → HasCotype q Cq X →
      ∀ m : (ι → β) → X →L[ℝ] Y, hkNorm s m ≠ ⊤ →
        RBounded (Set.range m) (C * Ct * Cq * (hkNorm s m).toReal) := by
  obtain ⟨C, hC, hemb⟩ := hardyKrause_embedding ι hs hsr
  have hr : 0 < r := by linarith
  refine ⟨C, hC, ?_⟩
  intro β X Y _ _ _ _ _ t q Ct Cq ht hq h hCt hY hCq hX m hm N T x hT
  choose ξ hξ using hT
  have h1 := hemb β (X →L[ℝ] Y) m
  set V := (hkNorm s m).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hm, ← ENNReal.ofReal_mul hC.le] at h1
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hx := signNorm_nonneg x
  set D := Ct * Cq * signNorm x with hD
  have hD0 : 0 ≤ D := by positivity
  set η := δ / (D + 1) with hη
  have hη0 : 0 < η := by positivity
  have h2 : gridAtomNorm r m < ENNReal.ofReal (C * V + η) :=
    h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  rw [gridAtomNorm, iInf_lt_iff] at h2
  obtain ⟨⟨⟨c, a⟩, g1, g2, g3, g4⟩, h3⟩ := h2
  dsimp only at g1 g2 g3 g4 h3
  have h3' : ∑' n, c n ≤ C * V + η := ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h3).le
  have hpart : ∀ u : Finset ℕ, signNorm (fun n => ∑ k ∈ u, c k • a k (ξ n) (x n)) ≤
      (∑' n, c n) * D := by
    intro u
    refine (signNorm_sum_le u fun k n => c k • a k (ξ n) (x n)).trans ?_
    calc _ ≤ ∑ k ∈ u, c k * D := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [signNorm_smul (g1 k)]
          exact mul_le_mul_of_nonneg_left ((g2 k).rBounded ht hq hr h hCt hY hCq hX N
            (fun n => a k (ξ n)) x fun n => ⟨ξ n, rfl⟩) (g1 k)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          gcongr
          exact g3.sum_le_tsum _ fun n _ => g1 n
  have hlim : Filter.Tendsto (fun u : Finset ℕ =>
      signNorm (fun n => ∑ k ∈ u, c k • a k (ξ n) (x n))) Filter.atTop
      (nhds (signNorm fun n => T n (x n))) := by
    have h5 : ∀ n, HasSum (fun k => c k • a k (ξ n) (x n)) (T n (x n)) := fun n => by
      have := (ContinuousLinearMap.apply ℝ Y (x n)).hasSum (g4 (ξ n))
      rw [hξ] at this
      simpa using this
    unfold signNorm
    refine Filter.Tendsto.rpow_const ?_ (Or.inr (by norm_num))
    refine Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun ε _ => ?_)
    refine Filter.Tendsto.rpow_const (Filter.Tendsto.norm ?_) (Or.inr (by norm_num))
    refine tendsto_finsetSum _ fun n _ => ?_
    have h6 : Filter.Tendsto (fun u : Finset ℕ => ∑ k ∈ u, c k • a k (ξ n) (x n)) Filter.atTop
        (nhds (T n (x n))) := h5 n
    exact h6.const_smul (ε n)
  calc _ ≤ (∑' n, c n) * D := le_of_tendsto' hlim hpart
    _ ≤ (C * V + η) * D := by gcongr
    _ = C * V * D + δ * (D / (D + 1)) := by rw [hη]; ring
    _ ≤ C * V * D + δ * 1 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = _ := by rw [hD]; ring

end MultidimSVariation
