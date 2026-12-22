import MultidimSVariation.Decomposition

/-!
# The Hardy-Krause `s`-variation norm and the atomic space

The Hardy-Krause norm is the sum over all sets `S` of variables of the Vitali `s`-variations in the
variables of `S`, the other variables being fixed at arbitrary points.  It is shown that the space
defined by this norm lies between the atomic spaces of exponents `s` and `τ > s`.
-/

open scoped BigOperators ENNReal

namespace MultidimSVariation

variable {ι β E : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] [NormedAddCommGroup E]

/-- The Vitali `s`-variation in the variables of `S`: the supremum over the product grids in these
variables and over all positions of the remaining variables.  For `i ∉ S` only the point `t i 1` is
used. For `S = ∅` this is the supremum of the norm. -/
noncomputable def faceVar (s : ℝ) (f : (ι → β) → E) (S : Finset ι) : ℝ≥0∞ :=
  ⨆ (t : { t : ι → ℕ → β // ∀ i, Monotone (t i) }) (N : ℕ),
    (∑ k ∈ Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0},
      ‖faceDiff S f (fun i => t.1 i (k i)) (fun i => t.1 i (k i + 1))‖ₑ ^ s) ^ (1 / s)

/-- The Hardy-Krause `s`-variation norm. -/
noncomputable def hkNorm (s : ℝ) (f : (ι → β) → E) : ℝ≥0∞ := ∑ S : Finset ι, faceVar s f S

/-- The supremum of the norm is one of the terms of the Hardy-Krause norm. -/
theorem enorm_le_hkNorm {s : ℝ} (hs : 0 < s) (f : (ι → β) → E) (x : ι → β) :
    ‖f x‖ₑ ≤ hkNorm s f := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun S => faceVar s f S) (fun _ _ => bot_le)
    (Finset.mem_univ ∅))
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun
    (t : { t : ι → ℕ → β // ∀ i, Monotone (t i) }) (N : ℕ) =>
      (∑ k ∈ Fintype.piFinset fun i : ι => if i ∈ (∅ : Finset ι) then Finset.range N else {0},
      ‖faceDiff ∅ f (fun i => t.1 i (k i)) (fun i => t.1 i (k i + 1))‖ₑ ^ s) ^ (1 / s))
    ⟨fun i _ => x i, fun _ => monotone_const⟩ 0)
  simp [faceDiff, Fintype.piFinset_singleton, ← ENNReal.rpow_mul, hs.ne']

/-- The extension of a function by zero to the points with a coordinate `⊥`. -/
noncomputable def groundExt (f : (ι → β) → E) (x : ι → WithBot β) : E :=
  if h : ∀ i, x i ≠ ⊥ then f fun i => (x i).unbot (h i) else 0

omit [DecidableEq ι] in
theorem groundExt_coe (f : (ι → β) → E) (y : ι → β) :
    groundExt f (fun i => (y i : WithBot β)) = f y := by
  simp [groundExt]

omit [DecidableEq ι] in
theorem groundExt_grounded (f : (ι → β) → E) : Grounded (groundExt f) := by
  rintro x ⟨i, hi⟩
  rw [groundExt, dite_eq_right]
  exact fun h => h i hi

theorem sum_rpow_le_rpow_sum {κ : Type*} {s : ℝ} (hs : 1 ≤ s) (J : Finset κ) (a : κ → ℝ≥0∞) :
    ∑ j ∈ J, a j ^ s ≤ (∑ j ∈ J, a j) ^ s := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hs)

/-- The Vitali variation of the extension by zero is bounded by the Hardy-Krause norm. -/
theorem vitaliVar_groundExt_le {s : ℝ} (hs : 1 ≤ s) (f : (ι → β) → E) :
    vitaliVar s (groundExt f) ≤ hkNorm s f := by
  classical
  have hs0 : 0 < s := by linarith
  refine iSup₂_le fun t N => ?_
  obtain ⟨t, ht⟩ := t
  rw [one_div, ENNReal.rpow_inv_le_iff hs0]
  dsimp only
  have hzero : ∀ k : ι → ℕ, (∃ i, t i (k i + 1) = ⊥) →
      boxDiff (groundExt f) (fun i => t i (k i)) (fun i => t i (k i + 1)) = 0 := by
    rintro k ⟨i, hi⟩
    refine boxDiff_eq_zero _ (i := i) ?_
    have := ht i (Nat.le_succ (k i))
    rw [Nat.succ_eq_add_one, hi, le_bot_iff] at this
    rw [hi, this]
  by_cases hex : ∀ i, ∃ n, t i n ≠ ⊥
  swap
  · push Not at hex
    obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_zero]
    · exact bot_le
    · intro k _
      rw [hzero k ⟨i, hi _⟩, eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
  let M : ι → ℕ := fun i => Nat.find (hex i)
  have hM : ∀ i, t i (M i) ≠ ⊥ := fun i => Nat.find_spec (hex i)
  have hM' : ∀ i n, t i n ≠ ⊥ → M i ≤ n := fun i n h => Nat.find_min' (hex i) h
  have hne : ∀ i n, M i ≤ n → t i n ≠ ⊥ := fun i n h h0 =>
    hM i (le_bot_iff.1 (h0 ▸ ht i h))
  let t' : ι → ℕ → β := fun i n => (t i (max n (M i))).unbot (hne i _ (le_max_right _ _))
  have ht' : ∀ i, Monotone (t' i) := fun i x y hxy => by
    simp only [t']
    rw [WithBot.unbot_le_iff, WithBot.coe_unbot]
    exact ht i (max_le_max hxy le_rfl)
  have ht'c : ∀ i n, M i ≤ n → ((t' i n : β) : WithBot β) = t i n := fun i n h => by
    simp only [t']
    rw [WithBot.coe_unbot, max_eq_left h]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Finset ι)))
    (g := fun k : ι → ℕ => Finset.univ.filter fun i => t i (k i) ≠ ⊥)
    (fun _ _ => Finset.mem_univ _)]
  refine le_trans (Finset.sum_le_sum fun S _ => ?_)
    (sum_rpow_le_rpow_sum hs Finset.univ fun S => faceVar s f S)
  let u : ι → ℕ → β := fun i n => if i ∈ S then t' i n else t' i 0
  have hu : ∀ i, Monotone (u i) := fun i x y hxy => by
    simp only [u]; split_ifs
    · exact ht' i hxy
    · exact le_rfl
  have hface : ∑ k ∈ Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0},
      ‖faceDiff S f (fun i => u i (k i)) (fun i => u i (k i + 1))‖ₑ ^ s ≤ faceVar s f S ^ s := by
    rw [← ENNReal.rpow_inv_le_iff hs0, ← one_div]
    exact le_iSup₂ (f := fun (t : { t : ι → ℕ → β // ∀ i, Monotone (t i) }) (N : ℕ) =>
      (∑ k ∈ Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0},
      ‖faceDiff S f (fun i => t.1 i (k i)) (fun i => t.1 i (k i + 1))‖ₑ ^ s) ^ (1 / s)) ⟨u, hu⟩ N
  refine le_trans ?_ hface
  rw [← Finset.sum_filter_ne_zero]
  set J := Finset.filter (fun k : ι → ℕ => ‖boxDiff (groundExt f) (fun i => t i (k i))
    (fun i => t i (k i + 1))‖ₑ ^ s ≠ 0) (Finset.filter (fun k : ι → ℕ =>
      (Finset.univ.filter fun i => t i (k i) ≠ ⊥) = S)
      (Fintype.piFinset fun _ : ι => Finset.range N)) with hJ
  have hmem : ∀ k ∈ J, (∀ i, k i < N) ∧ (∀ i, i ∈ S ↔ t i (k i) ≠ ⊥) ∧
      ∀ i, t i (k i + 1) ≠ ⊥ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    obtain ⟨hk3, hk4⟩ := Finset.mem_filter.1 hk1
    refine ⟨fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 hk3 i), fun i => ?_, fun i hi => ?_⟩
    · rw [← hk4]; simp
    · refine hk2 ?_
      rw [hzero k ⟨i, hi⟩, eNorm_zero, ENNReal.zero_rpow_of_pos hs0]
  have hout : ∀ k ∈ J, ∀ i ∉ S, k i + 1 = M i := by
    intro k hk i hi
    obtain ⟨_, h2, h3⟩ := hmem k hk
    refine le_antisymm ?_ (hM' i _ (h3 i))
    by_contra hlt
    exact hi ((h2 i).2 (hne i _ (by omega)))
  let r : (ι → ℕ) → ι → ℕ := fun k i => if i ∈ S then k i else 0
  have hr : Set.InjOn r J := by
    intro k hk k' hk' hkk
    funext i
    by_cases hi : i ∈ S
    · simpa [r, hi] using congrFun hkk i
    · have := hout k hk i hi
      have := hout k' hk' i hi
      omega
  have hval : ∀ k ∈ J, boxDiff (groundExt f) (fun i => t i (k i)) (fun i => t i (k i + 1)) =
      faceDiff S f (fun i => u i (r k i)) (fun i => u i (r k i + 1)) := by
    intro k hk
    obtain ⟨_, h2, h3⟩ := hmem k hk
    rw [boxDiff, faceDiff, faceDiff]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.powerset_mono.2 (Finset.subset_univ S)) ?_ ?_
    · intro T hT
      obtain ⟨_, hT⟩ := Finset.mem_sdiff.1 hT
      rw [Finset.mem_powerset, Finset.not_subset] at hT
      obtain ⟨i, hi, hiS⟩ := hT
      rw [groundExt_grounded f _ ⟨i, ?_⟩, smul_zero]
      rw [Finset.piecewise_eq_of_mem _ _ _ hi]
      by_contra h
      exact hiS ((h2 i).2 h)
    · intro T hT
      rw [← groundExt_coe f]
      congr 2
      funext i
      by_cases hi : i ∈ S
      · have h4 : M i ≤ k i := hM' i _ ((h2 i).1 hi)
        by_cases hiT : i ∈ T
        · simp only [Finset.piecewise_eq_of_mem _ _ _ hiT, u, r, hi, ite_true]
          exact ht'c i _ h4
        · simp only [Finset.piecewise_eq_of_notMem _ _ _ hiT, u, r, hi, ite_true]
          exact ht'c i _ (by omega)
      · have hiT : i ∉ T := fun h => hi (Finset.mem_powerset.1 hT h)
        simp only [Finset.piecewise_eq_of_notMem _ _ _ hiT, u, hi, ite_false]
        rw [hout k hk i hi]
        simp only [t']
        rw [WithBot.coe_unbot, Nat.zero_max]
  rw [Finset.sum_congr rfl fun k hk => by rw [hval k hk],
    ← Finset.sum_image (f := fun k => ‖faceDiff S f (fun i => u i (k i))
      (fun i => u i (k i + 1))‖ₑ ^ s) hr]
  refine Finset.sum_le_sum_of_subset fun k₀ hk₀ => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hk₀
  refine Fintype.mem_piFinset.2 fun i => ?_
  by_cases hi : i ∈ S
  · simpa [r, hi] using (hmem k hk).1 i
  · simp [r, hi]

/-- The atomic norm of exponent `τ` with respect to grid atoms: the infimum of the sums of the
coefficients over all representations as an absolutely convergent series of multiples of grid
atoms, and `∞` if there is no such representation. -/
noncomputable def gridAtomNorm [NormedSpace ℝ E] (τ : ℝ) (f : (ι → β) → E) : ℝ≥0∞ :=
  ⨅ p : { p : (ℕ → ℝ) × (ℕ → (ι → β) → E) // (∀ n, 0 ≤ p.1 n) ∧ (∀ n, IsGridAtom τ (p.2 n)) ∧
    Summable p.1 ∧ ∀ x, HasSum (fun n => p.1 n • p.2 n x) (f x) }, ENNReal.ofReal (∑' n, p.1.1 n)

/-- **Embedding of the Hardy-Krause space into the atomic space.** Let `1 ≤ s < τ`.  Every function
of finite Hardy-Krause `s`-variation norm is a series of multiples of grid atoms of exponent `τ`
which converges absolutely and uniformly, and the atomic norm is at most a constant times the
Hardy-Krause norm.  The constant depends only on `s`, `τ` and the number of variables. -/
theorem hardyKrause_embedding (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {s τ : ℝ}
    (hs : 1 ≤ s) (hτ : s < τ) : ∃ C : ℝ, 0 < C ∧
    ∀ (β E : Type*) [LinearOrder β] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι → β) → E),
      gridAtomNorm τ f ≤ ENNReal.ofReal C * hkNorm s f := by
  obtain ⟨C, hC, h⟩ := grounded_decomposition ι hs hτ
  refine ⟨C + 1, by linarith, ?_⟩
  intro β E _ _ _ f
  by_cases hfin : hkNorm s f = ⊤
  · rw [hfin, ENNReal.mul_top (by simpa using by linarith)]
    exact le_top
  set V := (hkNorm s f).toReal with hV
  have hVe : ENNReal.ofReal V = hkNorm s f := ENNReal.ofReal_toReal hfin
  have hgb : GridBound s (groundExt f) V := by
    rw [gridBound_iff (by linarith) _ ENNReal.toReal_nonneg, hVe]
    exact vitaliVar_groundExt_le hs f
  obtain ⟨c, a, h1, h2, h3, h4, h5⟩ := h (WithBot β) E (groundExt f) V ENNReal.toReal_nonneg
    (groundExt_grounded f) hgb
  obtain ⟨⟨e⟩⟩ : Nonempty (Nonempty (ℕ ≃ (ι → ℕ))) := by
    obtain ⟨_⟩ := nonempty_denumerable (ι → ℕ)
    exact ⟨⟨(Denumerable.eqv (ι → ℕ)).symm⟩⟩
  have hp : (∀ n, 0 ≤ c (e n)) ∧
      (∀ n, IsGridAtom τ fun y : ι → β => a (e n) fun i => (y i : WithBot β)) ∧
      (Summable fun n => c (e n)) ∧
      ∀ y : ι → β, HasSum (fun n => c (e n) • a (e n) fun i => (y i : WithBot β)) (f y) := by
    refine ⟨fun n => h1 _, fun n => ?_, h3.comp_injective e.injective, fun y => ?_⟩
    · obtain ⟨N, φ, k, g1, g2, g3, g4⟩ := h2 (e n)
      exact ⟨N, fun i y => φ i (y : WithBot β), k,
        fun i x y hxy => g1 i (WithBot.coe_le_coe.2 hxy), fun i x => g2 i _, g3, fun x => g4 _⟩
    · have := h5 fun i => (y i : WithBot β)
      rw [groundExt_coe] at this
      exact e.hasSum_iff.2 this
  refine (iInf_le _ ⟨(fun n => c (e n), fun n y => a (e n) fun i => (y i : WithBot β)), hp⟩).trans ?_
  dsimp only
  rw [e.tsum_eq c, ← hVe, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal (h4.trans ?_)
  gcongr
  linarith

omit [Fintype ι] in
/-- A mixed difference vanishes if one of the sides is degenerate. -/
theorem faceDiff_eq_zero {α : Type*} (S : Finset ι) (f : (ι → α) → E) {a b : ι → α} {i : ι}
    (hi : i ∈ S) (h : a i = b i) : faceDiff S f a b = 0 := by
  rw [faceDiff, ← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase i _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hiT : i ∉ T := fun h => Finset.notMem_erase i S (Finset.mem_powerset.1 hT h)
  have h1 : (insert i T).piecewise a b = T.piecewise a b := by
    rw [Finset.piecewise_insert]
    funext j
    by_cases hj : j = i
    · subst hj; simp [hiT, h]
    · simp [hj]
  rw [h1, Finset.card_insert_of_notMem hiT, pow_succ]
  simp

/-- The variation of a grid atom over a grid. -/
theorem IsGridAtom.grid_sum_le {τ : ℝ} (hτ : 1 ≤ τ) {a : (ι → β) → E} (ha : IsGridAtom τ a)
    (S : Finset ι) (t : ι → ℕ → β) (ht : ∀ i, Monotone (t i)) (N : ℕ) :
    (∑ k ∈ Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0},
      ‖faceDiff S a (fun i => t i (k i)) (fun i => t i (k i + 1))‖ ^ τ) ^ (1 / τ) ≤
      2 ^ S.card := by
  classical
  have hτ0 : 0 < τ := by linarith
  obtain ⟨M, φ, c, h1, h2, h3, h4⟩ := ha
  set G := Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0} with hG
  let nd : (ι → ℕ) → Prop := fun k => ∀ i ∈ S, φ i (t i (k i)) ≠ φ i (t i (k i + 1))
  let y : Finset ι → (ι → ℕ) → ι → ℕ := fun T k =>
    T.piecewise (fun i => φ i (t i (k i))) (fun i => φ i (t i (k i + 1)))
  let g : Finset ι → (ι → ℕ) → E := fun T k => if nd k then (-1 : ℤ) ^ T.card • c (y T k) else 0
  have hD : ∀ k, faceDiff S a (fun i => t i (k i)) (fun i => t i (k i + 1)) =
      ∑ T ∈ S.powerset, g T k := by
    intro k
    have e1 : faceDiff S a (fun i => t i (k i)) (fun i => t i (k i + 1)) =
        faceDiff S c (fun i => φ i (t i (k i))) (fun i => φ i (t i (k i + 1))) := by
      rw [faceDiff, faceDiff]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [h4]
      congr 2
      funext i
      by_cases hi : i ∈ T <;> simp [hi]
    by_cases hk : nd k
    · rw [e1, faceDiff]
      exact Finset.sum_congr rfl fun T _ => by simp only [g, hk, ite_true, y]
    · have hk' := hk
      simp only [nd, not_forall, not_not] at hk'
      obtain ⟨i, hi, hki⟩ := hk'
      rw [e1, faceDiff_eq_zero S c hi hki]
      simp [g, hk]
  have hT : ∀ T ∈ S.powerset, (∑ k ∈ G, ‖g T k‖ ^ τ) ^ (1 / τ) ≤ 1 := by
    intro T hTS
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) zero_le_one hτ0, Real.one_rpow]
    have hinj : Set.InjOn (y T) (G.filter nd) := by
      intro k hk k' hk' hkk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      obtain ⟨hk1', hk2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hk')
      funext i
      by_cases hi : i ∈ S
      · have key : ∀ m m', φ i (t i m) ≠ φ i (t i (m + 1)) → φ i (t i m') ≠ φ i (t i (m' + 1)) →
            m < m' → φ i (t i m) < φ i (t i m') ∧ φ i (t i (m + 1)) < φ i (t i (m' + 1)) := by
          intro m m' h5 h6 h7
          have h8 := h1 i (ht i (Nat.le_succ m))
          have h9 := h1 i (ht i (Nat.le_succ m'))
          have h10 := h1 i (ht i (Nat.succ_le_of_lt h7))
          simp only [Nat.succ_eq_add_one] at h8 h9 h10
          omega
        have e2 := congrFun hkk i
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := key _ _ (hk2 i hi) (hk2' i hi) hlt
          by_cases hiT : i ∈ T
          · simp only [y, Finset.piecewise_eq_of_mem _ _ _ hiT] at e2; omega
          · simp only [y, Finset.piecewise_eq_of_notMem _ _ _ hiT] at e2; omega
        · have := key _ _ (hk2' i hi) (hk2 i hi) hlt
          by_cases hiT : i ∈ T
          · simp only [y, Finset.piecewise_eq_of_mem _ _ _ hiT] at e2; omega
          · simp only [y, Finset.piecewise_eq_of_notMem _ _ _ hiT] at e2; omega
      · have e3 := Fintype.mem_piFinset.1 hk1 i
        have e4 := Fintype.mem_piFinset.1 hk1' i
        simp only [hi, ite_false, Finset.mem_singleton] at e3 e4
        rw [e3, e4]
    calc ∑ k ∈ G, ‖g T k‖ ^ τ = ∑ k ∈ G.filter nd, ‖c (y T k)‖ ^ τ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : nd k
          · refine Eq.trans ?_ (ite_eq_left hk).symm
            rw [show g T k = (-1 : ℤ) ^ T.card • c (y T k) from ite_eq_left hk]
            rcases neg_one_pow_eq_or ℤ T.card with h | h <;> simp [h]
          · rw [show g T k = 0 from ite_eq_right hk, norm_zero, Real.zero_rpow hτ0.ne']
            exact (ite_eq_right hk).symm
      _ = ∑ z ∈ (G.filter nd).image (y T), ‖c z‖ ^ τ :=
          (Finset.sum_image (f := fun z => ‖c z‖ ^ τ) hinj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hz
          refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
          by_cases hiT : i ∈ T
          · simp only [y, Finset.piecewise_eq_of_mem _ _ _ hiT]; exact h2 _ _
          · simp only [y, Finset.piecewise_eq_of_notMem _ _ _ hiT]; exact h2 _ _)
          fun _ _ _ => by positivity
      _ ≤ 1 := h3
  simp_rw [hD]
  refine (lp_sum_le hτ G S.powerset g).trans ((Finset.sum_le_sum hT).trans ?_)
  simp

/-- **Embedding of the atomic space into the Hardy-Krause space**, with the same exponent. -/
theorem hkNorm_le_gridAtomNorm [NormedSpace ℝ E] {τ : ℝ} (hτ : 1 ≤ τ) (f : (ι → β) → E) :
    hkNorm τ f ≤ 3 ^ Fintype.card ι * gridAtomNorm τ f := by
  have hτ0 : 0 < τ := by linarith
  have h3 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have h30 : (3 : ℝ≥0∞) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by simp)
  rw [gridAtomNorm, ENNReal.mul_iInf_of_ne h30 h3]
  refine le_iInf fun p => ?_
  obtain ⟨⟨c, a⟩, h1, h2, h4, h5⟩ := p
  dsimp only at h1 h2 h4 h5 ⊢
  have hface : ∀ S : Finset ι, faceVar τ f S ≤ 2 ^ S.card * ENNReal.ofReal (∑' n, c n) := by
    intro S
    refine iSup₂_le fun t N => ?_
    obtain ⟨t, ht⟩ := t
    dsimp only
    set G := Fintype.piFinset fun i : ι => if i ∈ S then Finset.range N else {0} with hG
    let D : ((ι → β) → E) → (ι → ℕ) → E := fun f k =>
      faceDiff S f (fun i => t i (k i)) (fun i => t i (k i + 1))
    have hpart : ∀ u : Finset ℕ,
        (∑ k ∈ G, ‖∑ n ∈ u, c n • D (a n) k‖ ^ τ) ^ (1 / τ) ≤ 2 ^ S.card * ∑' n, c n := by
      intro u
      refine (lp_sum_le hτ G u fun n k => c n • D (a n) k).trans ?_
      calc _ ≤ ∑ n ∈ u, c n * 2 ^ S.card := by
            refine Finset.sum_le_sum fun n _ => ?_
            have : ∀ k, ‖c n • D (a n) k‖ ^ τ = c n ^ τ * ‖D (a n) k‖ ^ τ := fun k => by
              rw [norm_smul, Real.norm_of_nonneg (h1 n), Real.mul_rpow (h1 n) (norm_nonneg _)]
            simp_rw [this]
            rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (h1 n) _)
              (Finset.sum_nonneg fun _ _ => by positivity), ← Real.rpow_mul (h1 n),
              mul_one_div_cancel hτ0.ne', Real.rpow_one]
            exact mul_le_mul_of_nonneg_left ((h2 n).grid_sum_le hτ S t ht N) (h1 n)
        _ ≤ _ := by
            rw [← Finset.sum_mul, mul_comm]
            gcongr
            exact h4.sum_le_tsum _ fun n _ => h1 n
    have hlim : ∀ k, HasSum (fun n => c n • D (a n) k) (D f k) := by
      intro k
      have : ∀ n, c n • D (a n) k = ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card •
          (c n • a n (T.piecewise (fun i => t i (k i)) (fun i => t i (k i + 1)))) := by
        intro n
        simp only [D, faceDiff, Finset.smul_sum]
        exact Finset.sum_congr rfl fun T _ => smul_comm _ _ _
      simp_rw [this]
      exact hasSum_sum fun T _ => (h5 _).const_smul _
    have hreal : (∑ k ∈ G, ‖D f k‖ ^ τ) ^ (1 / τ) ≤ 2 ^ S.card * ∑' n, c n := by
      refine le_of_tendsto' (x := Filter.atTop) ?_ hpart
      refine Filter.Tendsto.rpow_const ?_ (Or.inr (by positivity))
      exact tendsto_finsetSum _ fun k _ => (hlim k).norm.rpow_const (Or.inr hτ0.le)
    have e : ∀ k, ‖D f k‖ₑ ^ τ = ENNReal.ofReal (‖D f k‖ ^ τ) := fun k => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hτ0.le]
    calc (∑ k ∈ G, ‖D f k‖ₑ ^ τ) ^ (1 / τ)
        = ENNReal.ofReal ((∑ k ∈ G, ‖D f k‖ ^ τ) ^ (1 / τ)) := by
          simp_rw [e]
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
            ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)]
      _ ≤ ENNReal.ofReal (2 ^ S.card * ∑' n, c n) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; simp [ENNReal.ofReal_pow]
  refine (Finset.sum_le_sum fun S _ => hface S).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  congr 1
  have := Finset.prod_add (fun _ : ι => (2 : ℝ≥0∞)) (fun _ => 1) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ, one_pow, mul_one, Finset.powerset_univ] at this
  rw [← this]; norm_num

/-- The cells of a grid atom are products of order-convex sets. -/
theorem ordConnected_level {φ : β → ℕ} (hφ : Monotone φ) (k : ℕ) : (φ ⁻¹' {k}).OrdConnected :=
  Set.ordConnected_singleton.preimage_mono hφ

end MultidimSVariation
