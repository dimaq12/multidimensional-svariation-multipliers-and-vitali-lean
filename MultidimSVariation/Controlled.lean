import MultidimSVariation.Packing

/-!
# Finite variation over packings, and a reparametrisation

If the Vitali `s`-variation over product grids is finite, then the `s'`-variation over arbitrary
packings of boxes is finite for every `s' > s`.  The latter is superadditive, which gives in every
variable a bounded increasing function that controls all mixed differences.
-/

open scoped BigOperators

namespace MultidimSVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Powers of the logarithm are absorbed by a small power. -/
theorem log_absorb {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∃ L : ℕ, 2 * N ≤ 2 ^ L ∧
      (2 * ((L : ℝ) + 1)) ^ D ≤ C * (N : ℝ) ^ ε := by
  set δ := ε / (D + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set B := 2 * (1 / (δ * Real.log 2) + 1) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B ^ D * 4 ^ ε, by positivity, fun N hN => ⟨Nat.clog 2 (2 * N),
    Nat.le_pow_clog (by norm_num) _, ?_⟩⟩
  set L := Nat.clog 2 (2 * N) with hL
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (2 : ℝ) ^ L ≤ 4 * N := by
    have h1 : 0 < L := Nat.clog_pos (by norm_num) (by omega)
    have h2 : 2 ^ (L - 1) < 2 * N := Nat.pow_pred_clog_lt_self 2 (by omega)
    have h3 : 2 ^ L = 2 * 2 ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : 2 ^ L ≤ 4 * N := by omega
    exact_mod_cast this
  have h5 : (L : ℝ) * Real.log 2 ≤ Real.log (4 * N) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h4
  have h6 : Real.log (4 * N) ≤ (4 * N : ℝ) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ0
  have h7 : (1 : ℝ) ≤ (4 * N : ℝ) ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have h8 : 2 * ((L : ℝ) + 1) ≤ B * (4 * N : ℝ) ^ δ := by
    have : (L : ℝ) ≤ 1 / (δ * Real.log 2) * (4 * N : ℝ) ^ δ := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      calc (L : ℝ) * (δ * Real.log 2) = L * Real.log 2 * δ := by ring
        _ ≤ (4 * N : ℝ) ^ δ / δ * δ := by gcongr; exact h5.trans h6
        _ = _ := by field_simp
    rw [hB]; nlinarith
  calc (2 * ((L : ℝ) + 1)) ^ D ≤ (B * (4 * N : ℝ) ^ δ) ^ D :=
        Real.rpow_le_rpow (by positivity) h8 hD
    _ = B ^ D * (4 * N : ℝ) ^ (δ * D) := by
        rw [Real.mul_rpow hB0.le (by positivity), ← Real.rpow_mul (by positivity)]
    _ ≤ B ^ D * (4 * N : ℝ) ^ ε := by
        gcongr
        · linarith
        · rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    _ = _ := by rw [Real.mul_rpow (x := 4) (y := N) (by norm_num) (by positivity)]; ring

/-- A family all of whose subfamilies of `N` members have `ℓ^s`-sums bounded by `A N ^ ε` is
summable to every larger power. -/
theorem sum_rpow_le_of_subsets {κ : Type*} {s s' ε A : ℝ} (hs : 0 < s) (hs' : 0 < s') (hA : 0 ≤ A)
    (v : κ → ℝ) (hv : ∀ j, 0 ≤ v j) (n : ℕ) : ∀ J : Finset κ, J.card = n →
    (∀ J' ⊆ J, J'.Nonempty → ∑ j ∈ J', v j ^ s ≤ A * (J'.card : ℝ) ^ ε) →
    ∑ j ∈ J, v j ^ s' ≤
      A ^ (s' / s) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ ((ε - 1) * (s' / s)) := by
  classical
  induction n with
  | zero => intro J hJ _; simp [Finset.card_eq_zero.1 hJ]
  | succ n ih =>
    intro J hJ h
    have hne : J.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j₀, hj₀, hmin⟩ := J.exists_min_image v hne
    rw [← Finset.insert_erase hj₀, Finset.sum_insert (Finset.notMem_erase _ _),
      Finset.sum_range_succ, mul_add, add_comm]
    refine add_le_add (ih (J.erase j₀) (by rw [Finset.card_erase_of_mem hj₀]; omega)
      fun J' hJ' => h J' (hJ'.trans (Finset.erase_subset _ _))) ?_
    have h1 : (n + 1 : ℝ) * v j₀ ^ s ≤ A * (n + 1 : ℝ) ^ ε := by
      have h2 := h J subset_rfl hne
      have h3 : ∑ _j ∈ J, v j₀ ^ s ≤ ∑ j ∈ J, v j ^ s := Finset.sum_le_sum fun j hj =>
        Real.rpow_le_rpow (hv _) (hmin j hj) hs.le
      rw [Finset.sum_const, nsmul_eq_mul] at h3
      rw [hJ] at h2 h3
      push_cast at h2 h3
      exact h3.trans h2
    have h4 : v j₀ ^ s ≤ A * (n + 1 : ℝ) ^ (ε - 1) := by
      rw [Real.rpow_sub_one (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    calc v j₀ ^ s' = (v j₀ ^ s) ^ (s' / s) := by
          rw [← Real.rpow_mul (hv _)]; congr 1; field_simp
      _ ≤ (A * (n + 1 : ℝ) ^ (ε - 1)) ^ (s' / s) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hv _) _) h4 (by positivity)
      _ = _ := by rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul (by positivity)]

/-- **Grids and packings.** For `s' > s ≥ 1` the `s'`-variation over arbitrary packings of boxes is
bounded by the `s`-variation over product grids, with a constant depending only on `s`, `s'` and the
number of variables. -/
theorem controlled_variation (ι : Type*) [Fintype ι] [DecidableEq ι] {s s' : ℝ} (hs : 1 ≤ s)
    (hss : s < s') : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (α E κ : Type*) [LinearOrder α] [OrderBot α] [NormedAddCommGroup E] (f : (ι → α) → E) (V : ℝ),
      0 ≤ V → GridBound s f V → ∀ (J : Finset κ) (a b : κ → ι → α), IsPacking J a b →
        ∑ j ∈ J, ‖boxDiff f (a j) (b j)‖ ^ s' ≤ K * V ^ s' := by
  have hs0 : 0 < s := by linarith
  have hs0' : 0 < s' := by linarith
  set ε := (1 - s / s') / 2 with hε
  have hε0 : 0 < ε := by
    have : s / s' < 1 := (div_lt_one hs0').2 hss
    rw [hε]; linarith
  obtain ⟨C, hC, hCN⟩ := log_absorb (D := Fintype.card ι * s) (by positivity) hε0
  have hexp : (ε - 1) * (s' / s) < -1 := by
    have h1 : (ε - 1) * (s' / s) = -(s' / s + 1) / 2 := by
      rw [hε]; field_simp; ring
    have : 1 < s' / s := (one_lt_div hs0).2 hss
    rw [h1]; linarith
  have hsum : Summable fun k : ℕ => ((k : ℝ) + 1) ^ ((ε - 1) * (s' / s)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hexp)
    simpa using this
  refine ⟨C ^ (s' / s) * ∑' k : ℕ, ((k : ℝ) + 1) ^ ((ε - 1) * (s' / s)), by positivity, ?_⟩
  intro α E κ _ _ _ f V hV hf J a b hJ
  have h1 : ∀ J' ⊆ J, J'.Nonempty →
      ∑ j ∈ J', ‖boxDiff f (a j) (b j)‖ ^ s ≤ C * V ^ s * (J'.card : ℝ) ^ ε := by
    intro J' hJ' hne
    obtain ⟨L, hL, hL'⟩ := hCN J'.card (Finset.card_pos.2 hne)
    have h2 := packing_log_bound hs hV hf J' a b
      ⟨fun j hj => hJ.1 j (hJ' hj), fun j hj j' hj' => hJ.2 j (hJ' hj) j' (hJ' hj')⟩ L hL
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hs0,
      Real.mul_rpow (by positivity) hV, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    refine h2.trans ?_
    calc _ ≤ C * (J'.card : ℝ) ^ ε * V ^ s := by gcongr
      _ = _ := by ring
  refine (sum_rpow_le_of_subsets hs0 hs0' (by positivity) _ (fun _ => norm_nonneg _) _ J rfl
    h1).trans ?_
  have h3 : (C * V ^ s) ^ (s' / s) = C ^ (s' / s) * V ^ s' := by
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hV]
    congr 2; field_simp
  rw [h3]
  calc _ ≤ C ^ (s' / s) * V ^ s' * ∑' k : ℕ, ((k : ℝ) + 1) ^ ((ε - 1) * (s' / s)) := by
        gcongr
        exact hsum.sum_le_tsum _ fun _ _ => by positivity
    _ = _ := by ring

/-- **Reparametrisation.** If the `s'`-variation over packings is bounded by `K`, then in every
variable there is an increasing function with values in `[0, K]` whose increment over a side of a box
dominates the mixed difference over the box. -/
theorem exists_reparam {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] {s' K : ℝ}
    (f : (ι → α) → E)
    (hK : ∀ (J : Finset ℕ) (a b : ℕ → ι → α), IsPacking J a b →
      ∑ j ∈ J, ‖boxDiff f (a j) (b j)‖ ^ s' ≤ K) :
    ∃ W : ι → α → ℝ, (∀ i, Monotone (W i)) ∧ (∀ i x, 0 ≤ W i x ∧ W i x ≤ K) ∧
      ∀ i a b, (∀ i, a i ≤ b i) → ‖boxDiff f a b‖ ^ s' ≤ W i (b i) - W i (a i) := by
  let Ω : ι → α → Set ℝ := fun i x => {r | ∃ (N : ℕ) (a b : ℕ → ι → α),
    (∀ j < N, ∀ i, a j i ≤ b j i) ∧
    (∀ j < N, ∀ j' < N, j ≠ j' → b j i ≤ a j' i ∨ b j' i ≤ a j i) ∧
    (∀ j < N, b j i ≤ x) ∧ r = ∑ j ∈ Finset.range N, ‖boxDiff f (a j) (b j)‖ ^ s'}
  have h0 : ∀ i x, (0 : ℝ) ∈ Ω i x := fun i x =>
    ⟨0, fun _ _ => x, fun _ _ => x, by simp, by simp, by simp, by simp⟩
  have hb : ∀ i x, ∀ r ∈ Ω i x, r ≤ K := by
    rintro i x r ⟨N, a, b, h1, h2, _, rfl⟩
    exact hK _ a b ⟨fun j hj => h1 j (Finset.mem_range.1 hj), fun j hj j' hj' hne =>
      ⟨i, h2 j (Finset.mem_range.1 hj) j' (Finset.mem_range.1 hj') hne⟩⟩
  have hbdd : ∀ i x, BddAbove (Ω i x) := fun i x => ⟨K, hb i x⟩
  have hmono : ∀ i, Monotone fun x => sSup (Ω i x) := by
    intro i x y hxy
    refine csSup_le_csSup (hbdd i y) ⟨0, h0 i x⟩ ?_
    rintro r ⟨N, a, b, h1, h2, h3, h4⟩
    exact ⟨N, a, b, h1, h2, fun j hj => (h3 j hj).trans hxy, h4⟩
  refine ⟨fun i x => sSup (Ω i x), hmono,
    fun i x => ⟨le_csSup (hbdd i x) (h0 i x), csSup_le ⟨0, h0 i x⟩ (hb i x)⟩, ?_⟩
  intro i a b hab
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine csSup_le ⟨0, h0 i (a i)⟩ ?_
  rintro r ⟨N, a', b', h1, h2, h3, rfl⟩
  rw [le_sub_iff_add_le]
  refine le_csSup (hbdd i (b i)) ⟨N + 1, fun j => if j < N then a' j else a,
    fun j => if j < N then b' j else b, ?_, ?_, ?_, ?_⟩
  · intro j _ i
    dsimp only
    split_ifs with h
    · exact h1 j h i
    · exact hab i
  · intro j hj j' hj' hne
    dsimp only
    split_ifs with h h' h'
    · exact h2 j h j' h' hne
    · exact Or.inl (h3 j h)
    · exact Or.inr (h3 j' h')
    · omega
  · intro j _
    dsimp only
    split_ifs with h
    · exact (h3 j h).trans (hab i)
    · exact le_rfl
  · rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.1 hj]

end MultidimSVariation
