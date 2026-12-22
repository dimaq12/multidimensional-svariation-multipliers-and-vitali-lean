import Mathlib

/-!
# Mixed differences over boxes

For a function `f` of finitely many variables and two points `a`, `b`, the mixed difference
`boxDiff f a b` is the alternating sum of the values of `f` at the vertices of the box spanned by
`a` and `b`.  The main tool is `boxDiff_expand`: a decomposition of every side of a box gives a
decomposition of the mixed difference.
-/

open scoped BigOperators

namespace MultidimSVariation

variable {ι α E : Type*} [Fintype ι] [DecidableEq ι]

/-- The mixed difference of `f` in the variables of `S`; the variables outside `S` are fixed at the
corresponding coordinates of `b`. -/
def faceDiff [AddCommGroup E] (S : Finset ι) (f : (ι → α) → E) (a b : ι → α) : E :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card • f (T.piecewise a b)

/-- The mixed difference of `f` in all variables. -/
def boxDiff [AddCommGroup E] (f : (ι → α) → E) (a b : ι → α) : E :=
  faceDiff Finset.univ f a b

/-- In one variable the mixed difference is the increment. -/
theorem boxDiff_unique [Unique ι] [AddCommGroup E] (f : (ι → α) → E) (a b : ι → α) :
    boxDiff f a b = f b - f a := by
  have h : (Finset.univ : Finset ι) = insert default ∅ := by
    ext i; simp [Unique.eq_default i]
  rw [boxDiff, faceDiff, h, Finset.sum_powerset_insert (by simp)]
  have h2 : (insert default ∅ : Finset ι).piecewise a b = a := by
    funext i; simp [Unique.eq_default i]
  simp only [Finset.powerset_empty, Finset.sum_singleton, h2]
  simp [sub_eq_add_neg]

/-- The mixed difference as a sum over a finite set of points with product coefficients. -/
theorem boxDiff_eq_sum [DecidableEq α] [AddCommGroup E] (f : (ι → α) → E) (a b : ι → α)
    (P : Finset α) (ha : ∀ i, a i ∈ P) (hb : ∀ i, b i ∈ P) :
    boxDiff f a b = ∑ x ∈ Fintype.piFinset fun _ : ι => P,
      (∏ i, ((if x i = b i then (1 : ℤ) else 0) - (if x i = a i then 1 else 0))) • f x := by
  have key : ∀ z : ι → α, (∀ i, z i ∈ P) →
      f z = ∑ x ∈ Fintype.piFinset fun _ : ι => P,
        (∏ i, (if x i = z i then (1 : ℤ) else 0)) • f x := by
    intro z hz
    rw [Finset.sum_eq_single z]
    · simp
    · intro x _ hx
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_smul]
    · intro h; exact absurd (Fintype.mem_piFinset.2 hz) h
  have h1 : ∀ x : ι → α,
      (∏ i, ((if x i = b i then (1 : ℤ) else 0) - (if x i = a i then 1 else 0))) =
        ∑ T ∈ (Finset.univ : Finset ι).powerset,
          (-1 : ℤ) ^ T.card * ∏ i, (if x i = T.piecewise a b i then (1 : ℤ) else 0) := by
    intro x
    have : ∀ i, ((if x i = b i then (1 : ℤ) else 0) - (if x i = a i then 1 else 0)) =
        (-1) * (if x i = a i then 1 else 0) + (if x i = b i then (1 : ℤ) else 0) := by
      intro i; ring
    simp_rw [this]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    congr 1
    rw [← Finset.prod_mul_prod_compl T (fun i => if x i = T.piecewise a b i then (1 : ℤ) else 0),
      ← Finset.compl_eq_univ_sdiff]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
  simp_rw [h1, Finset.sum_smul]
  rw [Finset.sum_comm, boxDiff, faceDiff]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [key (T.piecewise a b) (fun i => by by_cases h : i ∈ T <;> simp [h, ha, hb]),
    Finset.smul_sum]
  simp_rw [mul_smul]

/-- If the increment of every function over each side `(a i, b i)` is the sum of its increments
over the pieces `(p i c, q i c)`, `c ∈ C`, then the mixed difference over the box is the sum of the
mixed differences over the product pieces. -/
theorem boxDiff_expand [AddCommGroup E] {κ : Type*} (f : (ι → α) → E) (a b : ι → α)
    (C : Finset κ) (p q : ι → κ → α)
    (h : ∀ i, ∀ F : α → ℤ, F (b i) - F (a i) = ∑ c ∈ C, (F (q i c) - F (p i c))) :
    boxDiff f a b = ∑ c ∈ Fintype.piFinset fun _ : ι => C,
      boxDiff f (fun i => p i (c i)) (fun i => q i (c i)) := by
  classical
  set P : Finset α := Finset.univ.image a ∪ Finset.univ.image b ∪
    (Finset.univ ×ˢ C).image (fun z : ι × κ => p z.1 z.2) ∪
    (Finset.univ ×ˢ C).image (fun z : ι × κ => q z.1 z.2) with hP
  have hp : ∀ i, ∀ c ∈ C, p i c ∈ P := fun i c hc => by
    simp only [hP, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact Or.inl (Or.inr ⟨(i, c), hc, rfl⟩)
  have hq : ∀ i, ∀ c ∈ C, q i c ∈ P := fun i c hc => by
    simp only [hP, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and]
    exact Or.inr ⟨(i, c), hc, rfl⟩
  rw [boxDiff_eq_sum f a b P (fun i => by simp [hP]) (fun i => by simp [hP])]
  have h2 : ∀ x : ι → α,
      (∏ i, ((if x i = b i then (1 : ℤ) else 0) - (if x i = a i then 1 else 0))) =
        ∑ c ∈ Fintype.piFinset fun _ : ι => C,
          ∏ i, ((if x i = q i (c i) then (1 : ℤ) else 0) - (if x i = p i (c i) then 1 else 0)) := by
    intro x
    exact (Finset.prod_congr rfl fun i _ => h i fun z => if x i = z then 1 else 0).trans
      (Finset.prod_univ_sum (fun _ => C)
        fun i c => (if x i = q i c then (1 : ℤ) else 0) - (if x i = p i c then 1 else 0))
  simp_rw [h2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' := Fintype.mem_piFinset.1 hc
  rw [boxDiff_eq_sum f _ _ P (fun i => hp i _ (hc' i)) (fun i => hq i _ (hc' i))]

/-- A degenerate box has mixed difference zero. -/
theorem boxDiff_eq_zero [AddCommGroup E] (f : (ι → α) → E) {a b : ι → α} {i : ι}
    (h : a i = b i) : boxDiff f a b = 0 := by
  classical
  rw [boxDiff_eq_sum f a b (Finset.univ.image a ∪ Finset.univ.image b) (fun i => by simp)
    (fun i => by simp)]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]), zero_smul]

/-- Interchanging the end points of some of the sides changes the mixed difference by a sign. -/
theorem norm_boxDiff_minmax [LinearOrder α] [NormedAddCommGroup E] (f : (ι → α) → E)
    (a b : ι → α) :
    ‖boxDiff f (fun i => min (a i) (b i)) (fun i => max (a i) (b i))‖ = ‖boxDiff f a b‖ := by
  classical
  have hP : ∀ i, a i ∈ Finset.univ.image a ∪ Finset.univ.image b := fun i => by simp
  have hQ : ∀ i, b i ∈ Finset.univ.image a ∪ Finset.univ.image b := fun i => by simp
  rw [boxDiff_eq_sum f a b _ hP hQ, boxDiff_eq_sum f _ _
    (Finset.univ.image a ∪ Finset.univ.image b)
    (fun i => by rcases min_choice (a i) (b i) with h | h <;> rw [h] <;> simp)
    (fun i => by rcases max_choice (a i) (b i) with h | h <;> rw [h] <;> simp)]
  set e : ℤ := ∏ i, (if a i ≤ b i then 1 else -1) with he
  have h1 : ∀ x : ι → α, (∏ i, ((if x i = max (a i) (b i) then (1 : ℤ) else 0) -
      (if x i = min (a i) (b i) then 1 else 0))) = e *
      ∏ i, ((if x i = b i then (1 : ℤ) else 0) - (if x i = a i then 1 else 0)) := by
    intro x
    rw [he, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : a i ≤ b i
    · simp [h]
    · simp [h, (not_le.1 h).le]
  simp_rw [h1, mul_smul]
  rw [← Finset.smul_sum]
  have h2 : e = 1 ∨ e = -1 := by
    rw [he]
    refine Finset.prod_induction _ (fun z : ℤ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
    · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
    · intro i _; split_ifs <;> simp
  rcases h2 with h | h <;> simp [h]

/-- A function is grounded if it vanishes as soon as one of the variables is the least element. -/
def Grounded [Bot α] [Zero E] (f : (ι → α) → E) : Prop := ∀ x, (∃ i, x i = ⊥) → f x = 0

/-- The value of a grounded function as a mixed difference. -/
theorem Grounded.boxDiff_bot [Bot α] [AddCommGroup E] {f : (ι → α) → E} (hf : Grounded f)
    (b : ι → α) : boxDiff f (fun _ => ⊥) b = f b := by
  rw [boxDiff, faceDiff, Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hT
    rw [hf _ ⟨i, by simp [hi]⟩, smul_zero]
  · simp

/-- The increment of a grounded function in one variable as a mixed difference. -/
theorem Grounded.boxDiff_update [Bot α] [AddCommGroup E] {f : (ι → α) → E} (hf : Grounded f)
    (z : ι → α) (i : ι) (x y : α) :
    boxDiff f (Function.update (fun _ => ⊥) i x) (Function.update z i y) =
      f (Function.update z i y) - f (Function.update z i x) := by
  rw [boxDiff, faceDiff, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i _)]
  have h0 : ∀ T ∈ (Finset.univ.erase i).powerset, T ≠ ∅ → ∃ j ∈ T, j ≠ i := by
    intro T hT hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact ⟨j, hj, (Finset.mem_erase.1 (Finset.mem_powerset.1 hT hj)).1⟩
  rw [Finset.sum_eq_single ∅, Finset.sum_eq_single ∅]
  · have : (insert i ∅ : Finset ι).piecewise (Function.update (fun _ => (⊥ : α)) i x)
        (Function.update z i y) = Function.update z i x := by
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [this]; simp [sub_eq_add_neg]
  · intro T hT hne
    obtain ⟨j, hj, hji⟩ := h0 T hT hne
    rw [hf _ ⟨j, by simp [hj, hji]⟩, smul_zero]
  · simp
  · intro T hT hne
    obtain ⟨j, hj, hji⟩ := h0 T hT hne
    rw [hf _ ⟨j, by simp [hj, hji]⟩, smul_zero]
  · simp

end MultidimSVariation
