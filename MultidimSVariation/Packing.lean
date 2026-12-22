import MultidimSVariation.GridVariation

/-!
# Packings of boxes and product grids

The mixed differences over `N` pairwise non-overlapping boxes, which need not come from a product
grid, are controlled by the Vitali `s`-variation with a loss of a power of `log N`.
-/

open scoped BigOperators

namespace MultidimSVariation

variable {ι α E : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [NormedAddCommGroup E]

/-- Decomposition of an interval of integers into dyadic intervals, at most two of each length. -/
theorem dyadic_pieces (L : ℕ) : ∀ u v : ℕ, u ≤ v → v ≤ 2 ^ L →
    ∃ p q : ℕ × Bool → ℕ,
      (∀ F : ℕ → ℤ, F v - F u =
        ∑ c ∈ Finset.range (L + 1) ×ˢ (Finset.univ : Finset Bool), (F (q c) - F (p c))) ∧
      ∀ c, (p c = q c ∨ ∃ m, p c = 2 ^ c.1 * m ∧ q c = 2 ^ c.1 * (m + 1)) ∧
        u ≤ p c ∧ p c ≤ q c ∧ q c ≤ v := by
  induction L with
  | zero =>
    intro u v huv hv
    refine ⟨fun _ => u, fun c => if c = (0, false) then v else u, ?_, ?_⟩
    · intro F
      rw [Finset.sum_product]
      simp
      ring
    · intro c
      refine ⟨?_, le_rfl, ?_, ?_⟩
      · by_cases hc : c = (0, false)
        · subst hc
          rcases huv.eq_or_lt with h | h
          · left; simpa using h
          · right; exact ⟨u, by simp, by simp at hv ⊢; omega⟩
        · left; simp [hc]
      · dsimp only; split_ifs <;> omega
      · dsimp only; split_ifs <;> omega
  | succ L ih =>
    intro u v huv hv
    rcases huv.eq_or_lt with h | h
    · subst h
      exact ⟨fun _ => u, fun _ => u, by simp, by simp⟩
    · rw [pow_succ] at hv
      obtain ⟨p, q, h1, h2⟩ := ih ((u + 1) / 2) (v / 2) (by omega) (by omega)
      refine ⟨fun c => if c.1 = 0 then (if c.2 then 2 * (v / 2) else u)
          else 2 * p (c.1 - 1, c.2),
        fun c => if c.1 = 0 then (if c.2 then v else 2 * ((u + 1) / 2))
          else 2 * q (c.1 - 1, c.2), ?_, ?_⟩
      · intro F
        rw [Finset.sum_product, Finset.sum_range_succ']
        have h3 := h1 fun x => F (2 * x)
        rw [Finset.sum_product] at h3
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
          ite_true, Fintype.sum_bool, Bool.false_eq_true] at h3 ⊢
        rw [← h3]; ring
      · rintro ⟨l, e⟩
        rcases l with _ | l
        · rcases e with _ | _
          · simp only [ite_true, Bool.false_eq_true, ite_false, pow_zero, one_mul]
            refine ⟨?_, le_rfl, by omega, by omega⟩
            rcases Nat.even_or_odd' u with ⟨m, hm | hm⟩
            · left; omega
            · right; exact ⟨u, rfl, by omega⟩
          · simp only [ite_true, pow_zero, one_mul]
            refine ⟨?_, by omega, by omega, le_rfl⟩
            rcases Nat.even_or_odd' v with ⟨m, hm | hm⟩
            · left; omega
            · right; exact ⟨2 * (v / 2), rfl, by omega⟩
        · obtain ⟨h3, h4, h5, h6⟩ := h2 (l, e)
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
          refine ⟨?_, by omega, by omega, by omega⟩
          rcases h3 with h3 | ⟨m, h7, h8⟩
          · left; rw [h3]
          · right; exact ⟨m, by rw [h7, pow_succ]; ring, by rw [h8, pow_succ]; ring⟩

/-- A finite set is contained in the range of a monotone sequence. -/
theorem exists_enumeration [OrderBot α] (P : Finset α) :
    ∃ (t : ℕ → α) (idx : α → ℕ), Monotone t ∧ (∀ x ∈ P, idx x < P.card ∧ t (idx x) = x) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≤ y → idx x ≤ idx y) ∧ ∀ c, (∀ x ∈ P, x ≤ c) → ∀ n, t n ≤ c := by
  induction P using Finset.induction_on_max with
  | empty => exact ⟨fun _ => ⊥, fun _ => 0, monotone_const, by simp, by simp, by simp⟩
  | insert m P hm ih =>
    obtain ⟨t, idx, ht, h1, h2, h3⟩ := ih
    have hmP : m ∉ P := fun h => lt_irrefl _ (hm m h)
    have htm : ∀ n, t n ≤ m := h3 m fun x hx => (hm x hx).le
    refine ⟨fun n => if n < P.card then t n else m, fun x => if x = m then P.card else idx x,
      ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only
      split_ifs
      · exact ht hxy
      · exact htm x
      · omega
      · exact le_rfl
    · intro x hx
      rw [Finset.card_insert_of_notMem hmP]
      by_cases h : x = m
      · simp [h]
      · obtain ⟨h4, h5⟩ := h1 x ((Finset.mem_insert.1 hx).resolve_left h)
        simp only [h, ite_false, h4, ite_true]
        exact ⟨by omega, h5⟩
    · intro x hx y hy hxy
      by_cases h : x = m
      · by_cases h' : y = m
        · simp [h, h']
        · exact absurd (hm y ((Finset.mem_insert.1 hy).resolve_left h')) (by rw [← h]; exact not_lt.2 hxy)
      · have hx' := (Finset.mem_insert.1 hx).resolve_left h
        by_cases h' : y = m
        · simp only [h, h', ite_false, ite_true]; exact (h1 x hx').1.le
        · simp only [h, h', ite_false]
          exact h2 x hx' y ((Finset.mem_insert.1 hy).resolve_left h') hxy
    · intro c hc n
      dsimp only
      split_ifs
      · exact h3 c (fun x hx => hc x (Finset.mem_insert_of_mem hx)) n
      · exact hc m (Finset.mem_insert_self _ _)

/-- Minkowski's inequality for finitely many summands. -/
theorem lp_sum_le {κ γ : Type*} {s : ℝ} (hs : 1 ≤ s) (J : Finset κ) (C : Finset γ)
    (g : γ → κ → E) :
    (∑ j ∈ J, ‖∑ c ∈ C, g c j‖ ^ s) ^ (1 / s) ≤ ∑ c ∈ C, (∑ j ∈ J, ‖g c j‖ ^ s) ^ (1 / s) := by
  classical
  have hs0 : 0 < s := by linarith
  induction C using Finset.induction_on with
  | empty => simp [Real.zero_rpow hs0.ne', hs0.ne']
  | insert c C hc ih =>
    simp_rw [Finset.sum_insert hc]
    calc _ ≤ (∑ j ∈ J, (‖g c j‖ + ‖∑ c ∈ C, g c j‖) ^ s) ^ (1 / s) := by
          gcongr with j _; exact norm_add_le _ _
      _ ≤ (∑ j ∈ J, ‖g c j‖ ^ s) ^ (1 / s) + (∑ j ∈ J, ‖∑ c ∈ C, g c j‖ ^ s) ^ (1 / s) :=
          Real.Lp_add_le_of_nonneg J hs (fun _ _ => norm_nonneg _) fun _ _ => norm_nonneg _
      _ ≤ _ := by gcongr

/-- A finite family of boxes which are pairwise separated in at least one variable. -/
def IsPacking {κ : Type*} (J : Finset κ) (a b : κ → ι → α) : Prop :=
  (∀ j ∈ J, ∀ i, a j i ≤ b j i) ∧
    ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ∃ i, b j i ≤ a j' i ∨ b j' i ≤ a j i

/-- **Logarithmic comparison.** For `N` pairwise non-overlapping boxes in `d` variables, with
`2 N ≤ 2 ^ L`, the `ℓ^s`-norm of the mixed differences is at most `(2 (L + 1)) ^ d` times the
Vitali `s`-variation over product grids. -/
theorem packing_log_bound [OrderBot α] {s : ℝ} (hs : 1 ≤ s) {f : (ι → α) → E} {V : ℝ}
    (hV : 0 ≤ V) (h : GridBound s f V) {κ : Type*} (J : Finset κ) (a b : κ → ι → α)
    (hJ : IsPacking J a b) (L : ℕ) (hL : 2 * J.card ≤ 2 ^ L) :
    (∑ j ∈ J, ‖boxDiff f (a j) (b j)‖ ^ s) ^ (1 / s) ≤
      (2 * ((L : ℝ) + 1)) ^ Fintype.card ι * V := by
  classical
  have hs0 : 0 < s := by linarith
  let P : ι → Finset α := fun i => J.image (fun j => a j i) ∪ J.image (fun j => b j i)
  have hPa : ∀ i, ∀ j ∈ J, a j i ∈ P i := fun i j hj =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (fun j => a j i) hj)
  have hPb : ∀ i, ∀ j ∈ J, b j i ∈ P i := fun i j hj =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (fun j => b j i) hj)
  have hPc : ∀ i, (P i).card ≤ 2 ^ L := fun i => by
    refine (Finset.card_union_le _ _).trans (le_trans ?_ hL)
    have h1 := Finset.card_image_le (s := J) (f := fun j => a j i)
    have h2 := Finset.card_image_le (s := J) (f := fun j => b j i)
    omega
  choose t idx ht h1 h2 _ using fun i => exists_enumeration (P i)
  have hpq : ∀ (j : κ) (i : ι), ∃ p q : ℕ × Bool → ℕ, j ∈ J →
      (∀ F : ℕ → ℤ, F (idx i (b j i)) - F (idx i (a j i)) =
        ∑ c ∈ Finset.range (L + 1) ×ˢ (Finset.univ : Finset Bool), (F (q c) - F (p c))) ∧
      ∀ c, (p c = q c ∨ ∃ m, p c = 2 ^ c.1 * m ∧ q c = 2 ^ c.1 * (m + 1)) ∧
        idx i (a j i) ≤ p c ∧ p c ≤ q c ∧ q c ≤ idx i (b j i) := by
    intro j i
    by_cases hj : j ∈ J
    · obtain ⟨p, q, h3⟩ := dyadic_pieces L (idx i (a j i)) (idx i (b j i))
        (h2 i _ (hPa i j hj) _ (hPb i j hj) (hJ.1 j hj i))
        ((h1 i _ (hPb i j hj)).1.le.trans (hPc i))
      exact ⟨p, q, fun _ => h3⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hj⟩
  choose p q hpq using hpq
  set C := Finset.range (L + 1) ×ˢ (Finset.univ : Finset Bool) with hC
  have hexp : ∀ j ∈ J, boxDiff f (a j) (b j) = ∑ c ∈ Fintype.piFinset fun _ : ι => C,
      boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i))) := by
    intro j hj
    refine boxDiff_expand f (a j) (b j) C (fun i c => t i (p j i c)) (fun i c => t i (q j i c)) ?_
    intro i F
    have := (hpq j i hj).1 fun n => F (t i n)
    rwa [(h1 i _ (hPb i j hj)).2, (h1 i _ (hPa i j hj)).2] at this
  have hpiece : ∀ c : ι → ℕ × Bool,
      (∑ j ∈ J, ‖boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i)))‖ ^ s) ^
        (1 / s) ≤ V := by
    intro c
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) hV hs0]
    set J' := J.filter fun j => ∀ i, p j i (c i) ≠ q j i (c i) with hJ'
    have e1 : ∑ j ∈ J, ‖boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i)))‖ ^ s =
        ∑ j ∈ J', ‖boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i)))‖ ^ s := by
      rw [hJ', Finset.sum_filter_of_ne]
      intro j _ hne i heq
      refine hne ?_
      rw [boxDiff_eq_zero f (i := i) (by rw [heq]), norm_zero, Real.zero_rpow hs0.ne']
    let m : κ → ι → ℕ := fun j i => p j i (c i) / 2 ^ (c i).1
    have hm : ∀ j ∈ J', ∀ i, p j i (c i) = 2 ^ (c i).1 * m j i ∧
        q j i (c i) = 2 ^ (c i).1 * (m j i + 1) := by
      intro j hj i
      obtain ⟨hj, hne⟩ := Finset.mem_filter.1 hj
      rcases ((hpq j i hj).2 (c i)).1 with h3 | ⟨m', h3, h4⟩
      · exact absurd h3 (hne i)
      · have : m j i = m' := by
          simp only [m]; rw [h3, Nat.mul_div_cancel_left _ (by positivity)]
        rw [this]; exact ⟨h3, h4⟩
    have hinj : Set.InjOn m J' := by
      intro j hj j' hj' hjj
      by_contra hne
      have hj0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
      have hj0' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).1
      obtain ⟨i, hi⟩ := hJ.2 j hj0 j' hj0' hne
      have e2 := hm j (Finset.mem_coe.1 hj) i
      have e3 := hm j' (Finset.mem_coe.1 hj') i
      rw [← hjj] at e3
      have e4 := (hpq j i hj0).2 (c i)
      have e5 := (hpq j' i hj0').2 (c i)
      have e6 : 0 < 2 ^ (c i).1 := by positivity
      have e7 : 2 ^ (c i).1 * (m j i + 1) = 2 ^ (c i).1 * m j i + 2 ^ (c i).1 := by ring
      rcases hi with hi | hi
      · have := h2 i _ (hPb i j hj0) _ (hPa i j' hj0') hi
        omega
      · have := h2 i _ (hPb i j' hj0') _ (hPa i j hj0) hi
        omega
    rw [e1]
    refine le_trans ?_ (h (fun i n => t i (2 ^ (c i).1 * n))
      (fun i x y hxy => ht i (Nat.mul_le_mul_left _ hxy)) (2 ^ L))
    have e8 : ∑ j ∈ J', ‖boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i)))‖ ^ s =
        ∑ k ∈ J'.image m, ‖boxDiff f (fun i => t i (2 ^ (c i).1 * k i))
          (fun i => t i (2 ^ (c i).1 * (k i + 1)))‖ ^ s := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp_rw [fun i => (hm j hj i).1, fun i => (hm j hj i).2]
    rw [e8]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    have hj0 := (Finset.mem_filter.1 hj).1
    have e4 := ((hpq j i hj0).2 (c i)).2.2.2
    have e9 := (h1 i _ (hPb i j hj0)).1.trans_le (hPc i)
    have e10 := (hm j hj i).2
    have e11 : m j i + 1 ≤ 2 ^ (c i).1 * (m j i + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  calc _ = (∑ j ∈ J, ‖∑ c ∈ Fintype.piFinset fun _ : ι => C,
        boxDiff f (fun i => t i (p j i (c i))) (fun i => t i (q j i (c i)))‖ ^ s) ^ (1 / s) := by
        rw [Finset.sum_congr rfl fun j hj => by rw [hexp j hj]]
    _ ≤ _ := lp_sum_le hs _ _ _
    _ ≤ ∑ c ∈ Fintype.piFinset fun _ : ι => C, V := Finset.sum_le_sum fun c _ => hpiece c
    _ = _ := by
        rw [Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul]
        simp [hC, mul_comm]

end MultidimSVariation
