import MultidimSVariation.Controlled

/-!
# Decomposition into atoms on product grids

A grounded function of finite Vitali `s`-variation is an absolutely convergent series of grid atoms
of exponent `τ`, for every `τ > s`.  The partitions are chosen for the given function: they are the
preimages of the dyadic partitions of the unit interval under the reparametrisation of
`exists_reparam`.
-/

open scoped BigOperators

namespace MultidimSVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A grid atom of exponent `τ`: a function that is constant on the cells of a finite product of
partitions into order-convex sets, with values of `ℓ^τ`-norm at most one.  The partition in the
variable `i` consists of the level sets of the increasing function `φ i` with values in
`{0, …, N - 1}`. -/
def IsGridAtom {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] (τ : ℝ) (a : (ι → α) → E) :
    Prop :=
  ∃ (N : ℕ) (φ : ι → α → ℕ) (c : (ι → ℕ) → E), (∀ i, Monotone (φ i)) ∧ (∀ i x, φ i x < N) ∧
    ∑ k ∈ Fintype.piFinset (fun _ : ι => Finset.range N), ‖c k‖ ^ τ ≤ 1 ∧
    ∀ x, a x = c fun i => φ i (x i)

/-- The number of the dyadic interval of length `2 ^ (-n)` which contains `w x`. -/
noncomputable def cell {α : Type*} (w : α → ℝ) (n : ℕ) (x : α) : ℕ := ⌊2 ^ n * w x⌋₊

open Classical in
/-- A point of the level set `{φ = k}`, or the least element if this set is empty. -/
noncomputable def rep {α : Type*} [Bot α] (φ : α → ℕ) (k : ℕ) : α :=
  if h : ∃ x, φ x = k then h.choose else ⊥

/-- The chosen point of the parent of the `k`-th cell of generation `n`. -/
noncomputable def parentRep {α : Type*} [Bot α] (w : α → ℝ) (n k : ℕ) : α :=
  if n = 0 then ⊥ else rep (cell w (n - 1)) (k / 2)

open Classical in
/-- The value of the step function with generations `n` on the cell `k`. -/
noncomputable def stepCoeff {α E : Type*} [Bot α] [AddCommGroup E] (f : (ι → α) → E)
    (w : ι → α → ℝ) (n k : ι → ℕ) : E :=
  if ∀ i, ∃ x, cell (w i) (n i) x = k i then
    boxDiff f (fun i => parentRep (w i) (n i) (k i)) (fun i => rep (cell (w i) (n i)) (k i))
  else 0

section cells

variable {α : Type*} {w : α → ℝ}

theorem cell_mono [Preorder α] (hw : Monotone w) (n : ℕ) : Monotone (cell w n) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (hw h) (by positivity))

theorem cell_lt (h1 : ∀ x, w x < 1) (n : ℕ) (x : α) : cell w n x < 2 ^ n := by
  rw [cell, Nat.floor_lt' (by positivity)]
  push_cast
  have : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith [h1 x]

theorem cell_succ_div (n : ℕ) (x : α) : cell w (n + 1) x / 2 = cell w n x := by
  have := Nat.floor_div_natCast (2 ^ (n + 1) * w x) 2
  rw [cell, cell, ← this]
  congr 1
  push_cast; rw [pow_succ]; ring

theorem abs_sub_le_of_cell (h0 : ∀ x, 0 ≤ w x) {n : ℕ} {x y : α} (h : cell w n x = cell w n y) :
    |w x - w y| ≤ (1 / 2) ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Nat.floor_le (mul_nonneg hp.le (h0 x))
  have h2 := Nat.floor_le (mul_nonneg hp.le (h0 y))
  have h3 := Nat.lt_floor_add_one (2 ^ n * w x)
  have h4 := Nat.lt_floor_add_one (2 ^ n * w y)
  have h5 : ((⌊2 ^ n * w x⌋₊ : ℕ) : ℝ) = (⌊2 ^ n * w y⌋₊ : ℕ) := by
    simpa only [cell] using congrArg (Nat.cast (R := ℝ)) h
  rw [h5] at h1 h3
  rw [one_div, inv_pow, abs_le]
  constructor
  · rw [neg_le_iff_add_nonneg, ← mul_le_mul_iff_right₀ hp, mul_zero, mul_add, mul_sub,
      mul_inv_cancel₀ hp.ne']
    linarith
  · rw [← mul_le_mul_iff_right₀ hp, mul_sub, mul_inv_cancel₀ hp.ne']
    linarith

theorem rep_spec [Bot α] {φ : α → ℕ} {k : ℕ} (h : ∃ x, φ x = k) : φ (rep φ k) = k := by
  rw [rep, dite_eq_left h]; exact h.choose_spec

theorem cell_parentRep [Bot α] {n k : ℕ} (h : ∃ x, cell w (n + 1) x = k) :
    cell w n (parentRep w (n + 1) k) = k / 2 := by
  obtain ⟨x, rfl⟩ := h
  rw [parentRep, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]
  exact rep_spec ⟨x, (cell_succ_div n x).symm⟩

/-- The two points of a step lie in one cell of the preceding generation. -/
theorem abs_step_le [Bot α] (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x < 1) {n k : ℕ}
    (h : ∃ x, cell w n x = k) :
    |w (rep (cell w n) k) - w (parentRep w n k)| ≤ 2 * (1 / 2) ^ n := by
  rcases n with _ | n
  · have a1 := h0 (rep (cell w 0) k)
    have a2 := h1 (rep (cell w 0) k)
    have a3 := h0 (parentRep w 0 k)
    have a4 := h1 (parentRep w 0 k)
    rw [pow_zero, mul_one, abs_le]; constructor <;> linarith
  · refine (abs_sub_le_of_cell h0 (n := n) ?_).trans (le_of_eq (by rw [pow_succ]; ring))
    rw [cell_parentRep h, ← cell_succ_div, rep_spec h]

/-- Telescoping over the generations. -/
theorem sum_step [Bot α] (F : α → ℤ) (x : α) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (F (rep (cell w n) (cell w n x)) -
      F (parentRep w n (cell w n x))) = F (rep (cell w N) (cell w N x)) - F ⊥ := by
  induction N with
  | zero => simp [parentRep]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, parentRep, ite_eq_right (Nat.succ_ne_zero N), Nat.add_sub_cancel,
      cell_succ_div]
    ring

end cells

variable {α E : Type*} [LinearOrder α] [OrderBot α] [NormedAddCommGroup E]

/-- The `ℓ^s`-norm of the values of a step function is controlled by the grid variation. -/
theorem sum_stepCoeff_le {s : ℝ} (hs : 0 < s) {f : (ι → α) → E} {V : ℝ} (hf : GridBound s f V)
    {w : ι → α → ℝ} (hw : ∀ i, Monotone (w i)) (n : ι → ℕ) :
    ∑ k ∈ Fintype.piFinset fun i => Finset.range (2 ^ n i), ‖stepCoeff f w n k‖ ^ s ≤
      2 ^ Fintype.card ι * V ^ s := by
  classical
  let F : (ι → Bool) → ι → Finset ℕ := fun e i => (Finset.range (2 ^ n i)).filter fun k =>
    (∃ x, cell (w i) (n i) x = k) ∧ (k % 2 = if e i then 1 else 0)
  let lo : ι → ℕ → α := fun i k => min (parentRep (w i) (n i) k) (rep (cell (w i) (n i)) k)
  let hi : ι → ℕ → α := fun i k => max (parentRep (w i) (n i) k) (rep (cell (w i) (n i)) k)
  have hF : ∀ e : ι → Bool, ∑ k ∈ Fintype.piFinset (F e),
      ‖boxDiff f (fun i => lo i (k i)) (fun i => hi i (k i))‖ ^ s ≤ V ^ s := by
    intro e
    refine hf.sum_blocks (F e) lo hi (fun i j _ => min_le_max) ?_
    intro i j hj j' hj' hlt
    obtain ⟨hj1, hj2, hj3⟩ := Finset.mem_filter.1 hj
    obtain ⟨hj1', hj2', hj3'⟩ := Finset.mem_filter.1 hj'
    rcases hn : n i with _ | m
    · rw [hn, pow_zero, Finset.mem_range] at hj1 hj1'; omega
    · rw [hn] at hj2 hj2'
      have hdiv : j / 2 < j' / 2 := by omega
      have c1 : ∀ z, z = parentRep (w i) (m + 1) j ∨ z = rep (cell (w i) (m + 1)) j →
          cell (w i) m z = j / 2 := by
        rintro z (rfl | rfl)
        · exact cell_parentRep hj2
        · rw [← cell_succ_div, rep_spec hj2]
      have c2 : ∀ z, z = parentRep (w i) (m + 1) j' ∨ z = rep (cell (w i) (m + 1)) j' →
          cell (w i) m z = j' / 2 := by
        rintro z (rfl | rfl)
        · exact cell_parentRep hj2'
        · rw [← cell_succ_div, rep_spec hj2']
      simp only [lo, hi, hn]
      have key : ∀ y z, cell (w i) m y = j / 2 → cell (w i) m z = j' / 2 → y ≤ z := by
        intro y z hy hz
        by_contra hyz
        have := cell_mono (hw i) m (not_le.1 hyz).le
        omega
      exact max_le (le_min (key _ _ (c1 _ (Or.inl rfl)) (c2 _ (Or.inl rfl)))
          (key _ _ (c1 _ (Or.inl rfl)) (c2 _ (Or.inr rfl))))
        (le_min (key _ _ (c1 _ (Or.inr rfl)) (c2 _ (Or.inl rfl)))
          (key _ _ (c1 _ (Or.inr rfl)) (c2 _ (Or.inr rfl))))
  calc ∑ k ∈ Fintype.piFinset fun i => Finset.range (2 ^ n i), ‖stepCoeff f w n k‖ ^ s
      ≤ ∑ e : ι → Bool, ∑ k ∈ Fintype.piFinset (F e), ‖stepCoeff f w n k‖ ^ s := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ι → Bool)))
          (g := fun k : ι → ℕ => fun i => decide (k i % 2 = 1)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        obtain ⟨hk, hne⟩ := Finset.mem_filter.1 hk
        obtain ⟨hk, hke⟩ := Finset.mem_filter.1 hk
        have hex : ∀ i, ∃ x, cell (w i) (n i) x = k i := by
          by_contra hcon
          refine hne ?_
          rw [stepCoeff, ite_eq_right hcon, norm_zero, Real.zero_rpow hs.ne']
        refine Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2
          ⟨Fintype.mem_piFinset.1 hk i, hex i, ?_⟩
        rw [← hke]
        by_cases h : k i % 2 = 1
        · simp [h]
        · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega
    _ ≤ ∑ _e : ι → Bool, V ^ s := by
        refine Finset.sum_le_sum fun e _ => le_trans (le_of_eq ?_) (hF e)
        refine Finset.sum_congr rfl fun k hk => ?_
        have hex : ∀ i, ∃ x, cell (w i) (n i) x = k i := fun i =>
          (Finset.mem_filter.1 (Fintype.mem_piFinset.1 hk i)).2.1
        rw [stepCoeff, ite_eq_left hex, ← norm_boxDiff_minmax]
    _ = _ := by simp [Finset.sum_const]

omit [OrderBot α] in
/-- The mixed difference between two arbitrary points, in terms of the reparametrisation. -/
theorem norm_boxDiff_rpow_le {s' A : ℝ} {f : (ι → α) → E} {w : ι → α → ℝ}
    (hw : ∀ i, Monotone (w i))
    (h : ∀ i a b, (∀ i, a i ≤ b i) → ‖boxDiff f a b‖ ^ s' ≤ A * (w i (b i) - w i (a i)))
    (i : ι) (a b : ι → α) : ‖boxDiff f a b‖ ^ s' ≤ A * |w i (b i) - w i (a i)| := by
  rw [← norm_boxDiff_minmax]
  refine (h i _ _ fun i => min_le_max).trans (le_of_eq ?_)
  congr 1
  rcases le_total (a i) (b i) with hab | hab
  · rw [max_eq_right hab, min_eq_left hab, abs_of_nonneg (sub_nonneg.2 (hw i hab))]
  · rw [max_eq_left hab, min_eq_right hab, abs_of_nonpos (sub_nonpos.2 (hw i hab))]; ring

/-- The values of the step functions are small in the supremum norm. -/
theorem norm_stepCoeff_rpow_le {s' A : ℝ} (hs' : 0 < s') (hA : 0 ≤ A) {f : (ι → α) → E}
    {w : ι → α → ℝ} (hw : ∀ i, Monotone (w i)) (h0 : ∀ i x, 0 ≤ w i x) (h1 : ∀ i x, w i x < 1)
    (h : ∀ i a b, (∀ i, a i ≤ b i) → ‖boxDiff f a b‖ ^ s' ≤ A * (w i (b i) - w i (a i)))
    (n k : ι → ℕ) (i : ι) : ‖stepCoeff f w n k‖ ^ s' ≤ 2 * A * (1 / 2) ^ n i := by
  rw [stepCoeff]
  split_ifs with hex
  · refine (norm_boxDiff_rpow_le hw h i _ _).trans ?_
    calc _ ≤ A * (2 * (1 / 2) ^ n i) := by
          gcongr; exact abs_step_le (h0 i) (h1 i) (hex i)
      _ = _ := by ring
  · rw [norm_zero, Real.zero_rpow hs'.ne']; positivity

/-- The partial sums of the decomposition over the cubes of generations. -/
theorem sum_stepCoeff_eq {f : (ι → α) → E} (hf : Grounded f) (w : ι → α → ℝ) (N : ℕ) (x : ι → α) :
    ∑ n ∈ Fintype.piFinset fun _ : ι => Finset.range (N + 1),
      stepCoeff f w n (fun i => cell (w i) (n i) (x i)) =
        f fun i => rep (cell (w i) N) (cell (w i) N (x i)) := by
  rw [← hf.boxDiff_bot, boxDiff_expand f (fun _ => ⊥)
    (fun i => rep (cell (w i) N) (cell (w i) N (x i))) (Finset.range (N + 1))
    (fun i n => parentRep (w i) n (cell (w i) n (x i)))
    (fun i n => rep (cell (w i) n) (cell (w i) n (x i)))
    (fun i F => (sum_step F (x i) N).symm)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [stepCoeff, ite_eq_left fun i => ⟨x i, rfl⟩]

/-- Continuity of a grounded function with respect to the reparametrisation. -/
theorem norm_sub_rpow_le {s' A δ : ℝ} (hs' : 0 < s') {f : (ι → α) → E} (hf : Grounded f)
    {w : ι → α → ℝ} (hw : ∀ i, Monotone (w i)) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (h : ∀ i a b, (∀ i, a i ≤ b i) → ‖boxDiff f a b‖ ^ s' ≤ A * (w i (b i) - w i (a i)))
    (x y : ι → α) (hxy : ∀ i, |w i (y i) - w i (x i)| ≤ δ) :
    ‖f y - f x‖ ≤ Fintype.card ι * (A * δ) ^ (1 / s') := by
  have key : ∀ Q : Finset ι, ‖f (Q.piecewise y x) - f x‖ ≤ Q.card * (A * δ) ^ (1 / s') := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | insert i Q hi ih =>
      have h1 : ‖f (Function.update (Q.piecewise y x) i (y i)) -
          f (Function.update (Q.piecewise y x) i (x i))‖ ≤ (A * δ) ^ (1 / s') := by
        rw [one_div, ← hf.boxDiff_update, Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
          (by positivity) hs']
        refine (norm_boxDiff_rpow_le hw h i _ _).trans ?_
        simp only [Function.update_self]
        gcongr; exact hxy i
      have h2 : Function.update (Q.piecewise y x) i (x i) = Q.piecewise y x := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [h2] at h1
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi]
      calc _ ≤ ‖f (Function.update (Q.piecewise y x) i (y i)) - f (Q.piecewise y x)‖ +
            ‖f (Q.piecewise y x) - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (A * δ) ^ (1 / s') + Q.card * (A * δ) ^ (1 / s') := add_le_add h1 ih
        _ = _ := by push_cast; ring
  simpa using key Finset.univ

/-- The geometric series over multi-indices. -/
theorem geometric_multi {η : ℝ} (h0 : 0 ≤ η) (h1 : η < 1) :
    Summable (fun n : ι → ℕ => η ^ ∑ i, n i) ∧
      ∑' n : ι → ℕ, η ^ ∑ i, n i ≤ (1 - η)⁻¹ ^ Fintype.card ι := by
  have key : ∀ u : Finset (ι → ℕ), ∑ n ∈ u, η ^ ∑ i, n i ≤ (1 - η)⁻¹ ^ Fintype.card ι := by
    intro u
    let N : ℕ := ∑ n ∈ u, ∑ i, n i
    have hsub : u ⊆ Fintype.piFinset fun _ : ι => Finset.range (N + 1) := by
      intro n hn
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun n : ι → ℕ => ∑ i, n i) (fun _ _ => Nat.zero_le _) hn)
    calc _ ≤ ∑ n ∈ Fintype.piFinset fun _ : ι => Finset.range (N + 1), η ^ ∑ i, n i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∏ _i : ι, ∑ k ∈ Finset.range (N + 1), η ^ k := by
          rw [Finset.prod_univ_sum]
          exact Finset.sum_congr rfl fun n _ => (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ _i : ι, (1 - η)⁻¹ := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => ?_
          rw [← tsum_geometric_of_lt_one h0 h1]
          exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by simp
  have hs := summable_of_sum_le (fun n : ι → ℕ => by positivity) key
  exact ⟨hs, hs.tsum_le_of_sum_le key⟩

omit [OrderBot α] in
theorem isGridAtom_zero {τ : ℝ} (hτ : 0 < τ) : IsGridAtom τ (fun _ : ι → α => (0 : E)) :=
  ⟨1, fun _ _ => 0, fun _ => 0, fun _ => monotone_const, by simp, by
    simp [Real.zero_rpow hτ.ne'], by simp⟩

/-- **Atomic decomposition.** Let `1 ≤ s < τ`.  A grounded function whose Vitali `s`-variation over
product grids is at most `V` is the sum of a series of multiples of grid atoms of exponent `τ`, and
the sum of the coefficients is at most `C V`, where `C` depends only on `s`, `τ` and the number of
variables.  No regularity of the function is assumed. -/
theorem grounded_decomposition (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] {s τ : ℝ}
    (hs : 1 ≤ s) (hτ : s < τ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (α E : Type*) [LinearOrder α] [OrderBot α] [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : (ι → α) → E) (V : ℝ), 0 ≤ V → Grounded f → GridBound s f V →
      ∃ (c : (ι → ℕ) → ℝ) (a : (ι → ℕ) → (ι → α) → E), (∀ n, 0 ≤ c n) ∧
        (∀ n, IsGridAtom τ (a n)) ∧ Summable c ∧ ∑' n, c n ≤ C * V ∧
        ∀ x, HasSum (fun n => c n • a n x) (f x) := by
  have hs0 : 0 < s := by linarith
  have hτ0 : 0 < τ := by linarith
  obtain ⟨K, hK0, hK⟩ := controlled_variation ι hs (show s < 2 * s by linarith)
  set s' := 2 * s with hs'
  have hs0' : 0 < s' := by positivity
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  set θ : ℝ := (1 / 2) ^ (1 / (s' * d)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  set B : ℝ := (2 * (K + 1)) ^ (1 / s') with hB
  have hB0 : 0 < B := by positivity
  set ρ : ℝ := (τ - s) / τ with hρ
  have hρ0 : 0 < ρ := div_pos (by linarith) hτ0
  set η : ℝ := θ ^ ρ with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := Real.rpow_lt_one hθ0.le hθ1 hρ0
  set M : ℝ := B ^ ρ * ((2 : ℝ) ^ Fintype.card ι) ^ (1 / τ) with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨hgs, hgt⟩ := geometric_multi (ι := ι) hη0.le hη1
  refine ⟨M * (1 - η)⁻¹ ^ Fintype.card ι, by
    have : 0 < 1 - η := by linarith
    positivity, ?_⟩
  intro α E _ _ _ _ f V hV hf hfV
  rcases hV.eq_or_lt with hV0 | hV0
  · subst hV0
    have hf0 : ∀ x, f x = 0 := fun x => by
      rw [← hf.boxDiff_bot]
      exact norm_le_zero_iff.1 (hfV.norm_boxDiff_le hs0 le_rfl fun _ => bot_le)
    exact ⟨fun _ => 0, fun _ _ => 0, fun _ => le_rfl, fun _ => isGridAtom_zero hτ0, summable_zero,
      by simp, fun x => by simp [hf0]⟩
  set A : ℝ := (K + 1) * V ^ s' with hA
  have hVs : 0 < V ^ s' := by positivity
  have hA0 : 0 < A := by positivity
  obtain ⟨W, hW1, hW2, hW3⟩ := exists_reparam f (hK α E ℕ f V hV hfV)
  set w : ι → α → ℝ := fun i x => W i x / A with hwdef
  have hw : ∀ i, Monotone (w i) := fun i x y h => by
    simp only [hwdef]; gcongr; exact hW1 i h
  have hw0 : ∀ i x, 0 ≤ w i x := fun i x => div_nonneg (hW2 i x).1 hA0.le
  have hw1 : ∀ i x, w i x < 1 := fun i x => by
    simp only [hwdef]
    rw [div_lt_one hA0, hA]
    linarith [(hW2 i x).2]
  have hwd : ∀ i a b, (∀ i, a i ≤ b i) → ‖boxDiff f a b‖ ^ s' ≤ A * (w i (b i) - w i (a i)) := by
    intro i a b hab
    refine (hW3 i a b hab).trans (le_of_eq ?_)
    simp only [hwdef]; field_simp
  -- supremum bound
  have hsup : ∀ n k : ι → ℕ, ‖stepCoeff f w n k‖ ≤ B * V * θ ^ ∑ i, n i := by
    intro n k
    set v := ‖stepCoeff f w n k‖ with hv
    have hv0 : 0 ≤ v := norm_nonneg _
    have h1 : (v ^ s') ^ Fintype.card ι ≤ (2 * A) ^ Fintype.card ι * (1 / 2) ^ ∑ i, n i := by
      have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset ι)) (f := fun _ => v ^ s')
        (g := fun i => 2 * A * (1 / 2) ^ n i) (fun _ _ => by positivity)
        fun i _ => norm_stepCoeff_rpow_le hs0' hA0.le hw hw0 hw1 hwd n k i
      rw [Finset.prod_const, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum] at this
      simpa using this
    have h2 : v ^ (s' * d) ≤ (B * V * θ ^ ∑ i, n i) ^ (s' * d) := by
      have e1 : v ^ (s' * d) = (v ^ s') ^ Fintype.card ι := by
        rw [Real.rpow_mul hv0, hd, Real.rpow_natCast]
      have e2 : (B * V * θ ^ ∑ i, n i) ^ (s' * d) =
          (2 * A) ^ Fintype.card ι * (1 / 2) ^ ∑ i, n i := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        · rw [Real.rpow_mul (by positivity), Real.mul_rpow hB0.le hV, hB,
            ← Real.rpow_mul (by positivity), one_div_mul_cancel hs0'.ne', Real.rpow_one, hd,
            Real.rpow_natCast, hA]
          ring
        · rw [← Real.rpow_natCast θ, ← Real.rpow_mul hθ0.le, hθ, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (1 / 2 : ℝ)]
          congr 1; field_simp
      rw [e1, e2]; exact h1
    exact (Real.rpow_le_rpow_iff hv0 (by positivity) (by positivity)).1 h2
  -- the coefficients
  set c : (ι → ℕ) → ℝ := fun n => M * V * η ^ ∑ i, n i with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hτsum : ∀ n : ι → ℕ, ∑ k ∈ Fintype.piFinset (fun i => Finset.range (2 ^ n i)),
      ‖stepCoeff f w n k‖ ^ τ ≤ c n ^ τ := by
    intro n
    set Q := B * V * θ ^ ∑ i, n i with hQ
    have hQ0 : 0 < Q := by positivity
    calc _ ≤ ∑ k ∈ Fintype.piFinset (fun i => Finset.range (2 ^ n i)),
          Q ^ (τ - s) * ‖stepCoeff f w n k‖ ^ s := by
          refine Finset.sum_le_sum fun k _ => ?_
          rcases (norm_nonneg (stepCoeff f w n k)).eq_or_lt with h | h
          · rw [← h, Real.zero_rpow hτ0.ne', Real.zero_rpow hs0.ne', mul_zero]
          · calc _ = ‖stepCoeff f w n k‖ ^ (τ - s) * ‖stepCoeff f w n k‖ ^ s := by
                  rw [← Real.rpow_add h]; congr 1; ring
              _ ≤ _ := by
                  gcongr
                  exact hsup n k
      _ ≤ Q ^ (τ - s) * (2 ^ Fintype.card ι * V ^ s) := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_stepCoeff_le hs0 hfV hw n
      _ = c n ^ τ := by
          have e1 : (M * V * η ^ ∑ i, n i) ^ τ =
              M ^ τ * V ^ τ * (η ^ ∑ i, n i) ^ τ := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hM0.le hV]
          have e2 : M ^ τ = B ^ (τ - s) * 2 ^ Fintype.card ι := by
            rw [hM, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0.le,
              ← Real.rpow_mul (x := (2 : ℝ) ^ Fintype.card ι) (by positivity) (1 / τ) τ,
              one_div_mul_cancel hτ0.ne', Real.rpow_one, hρ,
              div_mul_cancel₀ _ hτ0.ne']
          have e3 : (η ^ ∑ i, n i) ^ τ = (θ ^ ∑ i, n i) ^ (τ - s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hη0.le, hη,
              ← Real.rpow_mul hθ0.le, ← Real.rpow_mul hθ0.le, hρ]
            congr 1; field_simp
          have e4 : V ^ τ = V ^ (τ - s) * V ^ s := by rw [← Real.rpow_add hV0]; congr 1; ring
          simp only [hc]
          rw [e1, e2, e3, e4, hQ, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hB0.le hV]
          ring
  have hcsum : Summable c := hgs.mul_left (M * V)
  have hnorm : ∀ (n : ι → ℕ) (x : ι → α),
      ‖stepCoeff f w n (fun i => cell (w i) (n i) (x i))‖ ≤ c n := by
    intro n x
    have hmem : (fun i => cell (w i) (n i) (x i)) ∈
        Fintype.piFinset fun i => Finset.range (2 ^ n i) :=
      Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (cell_lt (hw1 i) _ _)
    have := (Finset.single_le_sum (f := fun k => ‖stepCoeff f w n k‖ ^ τ)
      (fun _ _ => by positivity) hmem).trans (hτsum n)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (hc0 n).le hτ0).1 this
  refine ⟨c, fun n x => (c n)⁻¹ • stepCoeff f w n (fun i => cell (w i) (n i) (x i)),
    fun n => (hc0 n).le, ?_, hcsum, ?_, ?_⟩
  · intro n
    refine ⟨2 ^ ∑ i, n i, fun i => cell (w i) (n i), fun k => if ∀ i, k i < 2 ^ n i then
      (c n)⁻¹ • stepCoeff f w n k else 0, fun i => cell_mono (hw i) _, ?_, ?_, ?_⟩
    · intro i x
      exact (cell_lt (hw1 i) _ _).trans_le (Nat.pow_le_pow_right (by norm_num)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    · calc _ ≤ ∑ k ∈ Fintype.piFinset (fun i => Finset.range (2 ^ n i)),
            ‖(c n)⁻¹ • stepCoeff f w n k‖ ^ τ := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : ι → ℕ => ∀ i, k i < 2 ^ n i)]
            rw [Finset.sum_eq_zero (s := Finset.filter (fun k : ι → ℕ => ¬ ∀ i, k i < 2 ^ n i) _),
              add_zero]
            · refine (Finset.sum_congr rfl fun k hk => ?_).trans_le
                (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
              · exact congrArg (fun z => ‖z‖ ^ τ) (ite_eq_left (Finset.mem_filter.1 hk).2)
              · intro k hk
                exact Fintype.mem_piFinset.2 fun i =>
                  Finset.mem_range.2 ((Finset.mem_filter.1 hk).2 i)
            · intro k hk
              refine (congrArg (fun z => ‖z‖ ^ τ) (ite_eq_right (Finset.mem_filter.1 hk).2)).trans ?_
              simp [Real.zero_rpow hτ0.ne']
        _ = (c n)⁻¹ ^ τ * ∑ k ∈ Fintype.piFinset (fun i => Finset.range (2 ^ n i)),
            ‖stepCoeff f w n k‖ ^ τ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hc0 n).le),
              Real.mul_rpow (inv_nonneg.2 (hc0 n).le) (norm_nonneg _)]
        _ ≤ (c n)⁻¹ ^ τ * c n ^ τ := by
            have := hc0 n
            gcongr; exact hτsum n
        _ = 1 := by
            rw [← Real.mul_rpow (inv_nonneg.2 (hc0 n).le) (hc0 n).le,
              inv_mul_cancel₀ (hc0 n).ne', Real.one_rpow]
    · intro x
      exact (ite_eq_left fun i => cell_lt (hw1 i) _ _).symm
  · rw [hc, tsum_mul_left]
    calc _ ≤ M * V * (1 - η)⁻¹ ^ Fintype.card ι := by gcongr
      _ = _ := by ring
  · intro x
    have e1 : (fun n => c n • (c n)⁻¹ • stepCoeff f w n (fun i => cell (w i) (n i) (x i))) =
        fun n => stepCoeff f w n (fun i => cell (w i) (n i) (x i)) := by
      funext n; rw [smul_inv_smul₀ (hc0 n).ne']
    simp only [e1]
    have hcau := cauchySeq_finset_of_norm_bounded hcsum fun n => hnorm n x
    have hlim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Fintype.piFinset fun _ : ι =>
        Finset.range (N + 1), stepCoeff f w n (fun i => cell (w i) (n i) (x i)))
        Filter.atTop (nhds (f x)) := by
      simp_rw [sum_stepCoeff_eq hf]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : ∀ N : ℕ, ‖f (fun i => rep (cell (w i) N) (cell (w i) N (x i))) - f x‖ ≤
          d * (A * (1 / 2) ^ N) ^ (1 / s') := fun N =>
        norm_sub_rpow_le hs0' hf hw hA0.le (by positivity) hwd x _ fun i =>
          abs_sub_le_of_cell (hw0 i) (rep_spec ⟨x i, rfl⟩)
      refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
      have h3 : Filter.Tendsto (fun N : ℕ => A * (1 / 2 : ℝ) ^ N) Filter.atTop (nhds (A * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul A
      have h4 := (h3.rpow_const (p := 1 / s') (Or.inr (by positivity))).const_mul d
      rwa [mul_zero, Real.zero_rpow (by positivity), mul_zero] at h4
    have htop : Filter.Tendsto (fun N : ℕ => Fintype.piFinset fun _ : ι => Finset.range (N + 1))
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_finset_of_monotone ?_ ?_
      · intro N N' h
        exact Fintype.piFinset_subset _ _ fun _ => Finset.range_mono (by omega)
      · intro n
        exact ⟨∑ i, n i, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))⟩
    exact tendsto_nhds_of_cauchySeq_of_subseq hcau htop hlim

end MultidimSVariation
