import MultidimSVariation.BoxDifference

/-!
# The Vitali `s`-variation over product grids
-/

open scoped BigOperators ENNReal

namespace MultidimSVariation

variable {ι α E : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [NormedAddCommGroup E]

/-- The Vitali `s`-variation: the supremum over all product grids of the `ℓ^s`-norm of the mixed
differences over the cells. -/
noncomputable def vitaliVar (s : ℝ) (f : (ι → α) → E) : ℝ≥0∞ :=
  ⨆ (t : { t : ι → ℕ → α // ∀ i, Monotone (t i) }) (N : ℕ),
    (∑ k ∈ Fintype.piFinset fun _ : ι => Finset.range N,
      ‖boxDiff f (fun i => t.1 i (k i)) (fun i => t.1 i (k i + 1))‖ₑ ^ s) ^ (1 / s)

/-- The bound `V` for the Vitali `s`-variation, written with real numbers. -/
def GridBound (s : ℝ) (f : (ι → α) → E) (V : ℝ) : Prop :=
  ∀ t : ι → ℕ → α, (∀ i, Monotone (t i)) → ∀ N : ℕ,
    ∑ k ∈ Fintype.piFinset fun _ : ι => Finset.range N,
      ‖boxDiff f (fun i => t i (k i)) (fun i => t i (k i + 1))‖ ^ s ≤ V ^ s

theorem gridBound_iff {s : ℝ} (hs : 0 < s) (f : (ι → α) → E) {V : ℝ} (hV : 0 ≤ V) :
    GridBound s f V ↔ vitaliVar s f ≤ ENNReal.ofReal V := by
  have key : ∀ (t : ι → ℕ → α) (N : ℕ),
      (∑ k ∈ Fintype.piFinset fun _ : ι => Finset.range N,
        ‖boxDiff f (fun i => t i (k i)) (fun i => t i (k i + 1))‖ₑ ^ s) ^ (1 / s) ≤
          ENNReal.ofReal V ↔
      ∑ k ∈ Fintype.piFinset fun _ : ι => Finset.range N,
        ‖boxDiff f (fun i => t i (k i)) (fun i => t i (k i + 1))‖ ^ s ≤ V ^ s := by
    intro t N
    rw [one_div, ENNReal.rpow_inv_le_iff hs, ENNReal.ofReal_rpow_of_nonneg hV hs.le]
    have : ∀ v : E, ‖v‖ₑ ^ s = ENNReal.ofReal (‖v‖ ^ s) := fun v => by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs.le]
    simp_rw [this]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  constructor
  · exact fun h => iSup₂_le fun t N => (key _ _).2 (h t.1 t.2 N)
  · exact fun h t ht N => (key t N).1 ((le_iSup₂ (f := fun
      (t : { t : ι → ℕ → α // ∀ i, Monotone (t i) }) (N : ℕ) =>
        (∑ k ∈ Fintype.piFinset fun _ : ι => Finset.range N,
      ‖boxDiff f (fun i => t.1 i (k i)) (fun i => t.1 i (k i + 1))‖ₑ ^ s) ^ (1 / s))
        ⟨t, ht⟩ N).trans h)

/-- A finite sequence of non-overlapping intervals consists of cells of a grid. -/
theorem exists_grid (F : Finset ℕ) (a b : ℕ → α) (hab : ∀ j ∈ F, a j ≤ b j)
    (hlt : ∀ i ∈ F, ∀ j ∈ F, i < j → b i ≤ a j) (L : α) (hL : ∀ j ∈ F, L ≤ a j) :
    ∃ (t : ℕ → α) (e : ℕ → ℕ) (M : ℕ), Monotone t ∧ Set.InjOn e F ∧
      (∀ j ∈ F, e j + 1 ≤ M ∧ t (e j) = a j ∧ t (e j + 1) = b j) ∧
      ∀ c, L ≤ c → (∀ j ∈ F, b j ≤ c) → ∀ n, t n ≤ c := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨fun _ => L, id, 0, monotone_const, by simp, by simp, fun c hc _ _ => hc⟩
  | insert m F hm ih =>
    obtain ⟨t, e, M, ht, he, h1, h2⟩ := ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hlt i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun j hj => hL j (Finset.mem_insert_of_mem hj))
    have hmF : m ∉ F := fun h => lt_irrefl _ (hm m h)
    have hta : ∀ n, t n ≤ a m := h2 (a m) (hL m (Finset.mem_insert_self _ _)) fun j hj =>
      hlt j (Finset.mem_insert_of_mem hj) m (Finset.mem_insert_self _ _) (hm j hj)
    have hm' := hab m (Finset.mem_insert_self _ _)
    refine ⟨fun n => if n ≤ M then t n else if n = M + 1 then a m else b m,
      fun j => if j = m then M + 1 else e j, M + 2, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      dsimp only
      split_ifs with h3 h4 h5 h6 h7 h8 h9
      · exact ht hxy
      · exact hta x
      · exact (hta x).trans hm'
      · omega
      · exact le_rfl
      · exact hm'
      · omega
      · omega
      · exact le_rfl
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      dsimp only at hxy
      split_ifs at hxy with h3 h4 h5
      · rw [h3, h4]
      · have := (h1 y (hy.resolve_left h4)).1; omega
      · have := (h1 x (hx.resolve_left h3)).1; omega
      · exact he (hx.resolve_left h3) (hy.resolve_left h5) hxy
    · intro j hj
      by_cases h3 : j = m
      · subst h3; simp
      · obtain ⟨h4, h5, h6⟩ := h1 j ((Finset.mem_insert.1 hj).resolve_left h3)
        have h7 : e j ≤ M := by omega
        simp only [h3, ite_false, h7, h4, ite_true]
        exact ⟨by omega, h5, h6⟩
    · intro c hc hbc n
      have hb := hbc m (Finset.mem_insert_self _ _)
      dsimp only
      split_ifs
      · exact h2 c hc (fun j hj => hbc j (Finset.mem_insert_of_mem hj)) n
      · exact hm'.trans hb
      · exact hb

/-- The Vitali variation controls the mixed differences over all products of finite sequences of
non-overlapping intervals. -/
theorem GridBound.sum_blocks [OrderBot α] {s : ℝ} {f : (ι → α) → E} {V : ℝ}
    (h : GridBound s f V) (F : ι → Finset ℕ) (a b : ι → ℕ → α)
    (hab : ∀ i, ∀ j ∈ F i, a i j ≤ b i j)
    (hlt : ∀ i, ∀ j ∈ F i, ∀ j' ∈ F i, j < j' → b i j ≤ a i j') :
    ∑ j ∈ Fintype.piFinset F, ‖boxDiff f (fun i => a i (j i)) (fun i => b i (j i))‖ ^ s ≤
      V ^ s := by
  have h0 := fun i => exists_grid (F i) (a i) (b i) (hab i) (hlt i) ⊥ (fun _ _ => bot_le)
  choose t e M ht he h1 _ using h0
  refine le_trans ?_ (h t ht (∑ i, M i))
  have hinj : Set.InjOn (fun j : ι → ℕ => fun i => e i (j i)) (Fintype.piFinset F) := by
    intro x hx y hy hxy
    funext i
    exact he i (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hx) i)
      (Fintype.mem_piFinset.1 (Finset.mem_coe.1 hy) i) (congrFun hxy i)
  have h2 : ∑ j ∈ Fintype.piFinset F, ‖boxDiff f (fun i => a i (j i)) (fun i => b i (j i))‖ ^ s =
      ∑ k ∈ (Fintype.piFinset F).image (fun j : ι → ℕ => fun i => e i (j i)),
        ‖boxDiff f (fun i => t i (k i)) (fun i => t i (k i + 1))‖ ^ s := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Fintype.mem_piFinset.1 hj
    have e1 : (fun i => a i (j i)) = fun i => t i (e i (j i)) :=
      funext fun i => ((h1 i _ (hj' i)).2.1).symm
    have e2 : (fun i => b i (j i)) = fun i => t i (e i (j i) + 1) :=
      funext fun i => ((h1 i _ (hj' i)).2.2).symm
    rw [e1, e2]
  rw [h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro k hk
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
  refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
  have := (h1 i _ (Fintype.mem_piFinset.1 hj i)).1
  have h3 : M i ≤ ∑ i, M i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Every single mixed difference is bounded by the Vitali variation. -/
theorem GridBound.norm_boxDiff_le [OrderBot α] {s : ℝ} (hs : 0 < s) {f : (ι → α) → E} {V : ℝ}
    (hV : 0 ≤ V) (h : GridBound s f V) {a b : ι → α} (hab : ∀ i, a i ≤ b i) :
    ‖boxDiff f a b‖ ≤ V := by
  have := h.sum_blocks (fun _ => {0}) (fun i _ => a i) (fun i _ => b i) (fun i _ _ => hab i)
    (fun i j hj j' hj' hl => by simp at hj hj'; omega)
  rw [Fintype.piFinset_singleton, Finset.sum_singleton] at this
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) hV hs).1 this

end MultidimSVariation
