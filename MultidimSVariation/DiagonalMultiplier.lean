import MultidimSVariation.ShapiroSequence

/-!
# Variation in each variable separately does not suffice

For `d ≥ 2` a symbol on `ℝ^d` with values in `{-1, 0, 1}` is defined whose restriction to every line
parallel to a coordinate axis is a multiple of the indicator function of one interval, or constant,
and which is a Fourier multiplier of `L^p` for no `1 ≤ p < ∞` with `p ≠ 2`.
-/

open scoped BigOperators ENNReal FourierTransform SchwartzMap ContDiff RealInnerProductSpace
open MeasureTheory

namespace MultidimSVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of `± 1` times the indicator functions of the squares `[k, k + 1) × [k, k + 1)` in the
variables `i₀`, `j₀`, with the Rudin-Shapiro signs. -/
noncomputable def diagSymbol (i₀ j₀ : ι) (ξ : ι → ℝ) : ℝ :=
  if 0 ≤ ξ i₀ ∧ ⌊ξ i₀⌋ = ⌊ξ j₀⌋ then shapiro ⌊ξ i₀⌋.toNat else 0

omit [Fintype ι] [DecidableEq ι] in
theorem abs_diagSymbol_le (i₀ j₀ : ι) (ξ : ι → ℝ) : |diagSymbol i₀ j₀ ξ| ≤ 1 := by
  rw [diagSymbol]; split_ifs
  · exact (abs_shapiro _).le
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_diagSymbol (i₀ j₀ : ι) : Measurable (diagSymbol i₀ j₀) := by
  have h1 : Measurable fun ξ : ι → ℝ => ⌊ξ i₀⌋ := Int.measurable_floor.comp (measurable_pi_apply i₀)
  have h2 : Measurable fun ξ : ι → ℝ => ⌊ξ j₀⌋ := Int.measurable_floor.comp (measurable_pi_apply j₀)
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_le measurable_const (measurable_pi_apply i₀)).inter
      (measurableSet_eq_fun h1 h2)
  · exact (measurable_from_top (f := fun n : ℤ => shapiro n.toNat)).comp h1

/-- The variation of a multiple of the indicator function of an interval. -/
theorem variation_step_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : |c| ≤ 1)
    (hf : ∀ u, f u = if u ∈ Set.Ico a b then c else 0) : eVariationOn f Set.univ ≤ 2 := by
  let G : ℝ → ℝ := fun x => (if a ≤ x then 1 else 0) + (if b ≤ x then 1 else 0)
  have hG : ∀ x, 0 ≤ G x ∧ G x ≤ 2 := fun x => by
    simp only [G]; split_ifs <;> norm_num
  have hGm : Monotone G := by
    intro x y hxy
    simp only [G]
    refine add_le_add ?_ ?_ <;> split_ifs <;> linarith
  have h1 : ∀ x y, x ≤ y → edist (f y) (f x) ≤ ENNReal.ofReal (G y - G x) := by
    intro x y hxy
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le] at hc
    rw [hf, hf, abs_le]
    simp only [G, Set.mem_Ico]
    split_ifs <;> constructor <;> first | linarith | (exfalso; grind)
  refine iSup_le fun p => ?_
  obtain ⟨n, u, hu, hu'⟩ := p
  dsimp only
  calc _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (G (u (i + 1)) - G (u i)) :=
        Finset.sum_le_sum fun i _ => h1 _ _ (hu (Nat.le_succ i))
    _ = ENNReal.ofReal (G (u n) - G (u 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (hGm (hu (Nat.le_succ i))),
          Finset.sum_range_sub (fun i => G (u i))]
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith [(hG (u n)).2, (hG (u 0)).1])
    _ = 2 := by simp

omit [Fintype ι] in
/-- The variation of the symbol in each variable, over the whole line and for all positions of the
other variables, is at most two. -/
theorem diagSymbol_line_variation {i₀ j₀ : ι} (hij : i₀ ≠ j₀) (ξ : ι → ℝ) (i : ι) :
    eVariationOn (fun u : ℝ => diagSymbol i₀ j₀ (Function.update ξ i u)) Set.univ ≤ 2 := by
  have key : ∀ n : ℤ, ∀ g : ℝ → ℝ,
      (∀ u, g u = if 0 ≤ u ∧ ⌊u⌋ = n then shapiro n.toNat else 0) →
      eVariationOn g Set.univ ≤ 2 := by
    intro n g hg
    by_cases hn : 0 ≤ n
    · refine variation_step_le (a := n) (b := n + 1) (c := shapiro n.toNat) (by linarith)
        (abs_shapiro _).le fun u => ?_
      rw [hg]
      congr 1
      rw [Int.floor_eq_iff, Set.mem_Ico, eq_iff_iff]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_trans (by exact_mod_cast hn) h.1, h⟩
    · refine variation_step_le (a := 0) (b := 0) (c := 0) le_rfl (by simp) fun u => ?_
      rw [hg, ite_eq_right]
      · simp
      · rintro ⟨h1, h2⟩
        exact hn (h2 ▸ Int.floor_nonneg.2 h1)
  by_cases h1 : i = i₀
  · subst h1
    refine key ⌊ξ j₀⌋ _ fun u => ?_
    simp only [diagSymbol, Function.update_self, Function.update_of_ne hij.symm]
    split_ifs with h
    · rw [h.2]
    · rfl
  · by_cases h2 : i = j₀
    · subst h2
      by_cases h3 : 0 ≤ ξ i₀
      · refine key ⌊ξ i₀⌋ _ fun u => ?_
        simp only [diagSymbol, Function.update_self, Function.update_of_ne hij, h3, true_and]
        by_cases h4 : ⌊ξ i₀⌋ = ⌊u⌋
        · rw [ite_eq_left h4, ite_eq_left ⟨Int.floor_nonneg.1 (h4 ▸ Int.floor_nonneg.2 h3), h4.symm⟩]
        · rw [ite_eq_right h4, ite_eq_right fun h => h4 h.2.symm]
      · refine variation_step_le (a := 0) (b := 0) (c := 0) le_rfl (by simp) fun u => ?_
        simp [diagSymbol, Function.update_of_ne hij, h3]
    · have : (fun u : ℝ => diagSymbol i₀ j₀ (Function.update ξ i u)) = fun _ => diagSymbol i₀ j₀ ξ := by
        funext u
        simp only [diagSymbol, Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
      rw [this]
      refine le_trans (le_of_eq (eVariationOn.constant_on ?_)) bot_le
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; rfl

/-- The Fourier multiplier with symbol `m` on Schwartz functions, given by the inverse Fourier
integral of `m · 𝓕 f`. -/
noncomputable def multiplier (m : (ι → ℝ) → ℝ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    EuclideanSpace ℝ ι → ℂ :=
  𝓕⁻ fun ξ => (m (fun i => ξ i) : ℂ) * 𝓕 f ξ

omit [DecidableEq ι] in
/-- For a bounded measurable symbol the integral which defines the multiplier converges
absolutely. -/
theorem integrable_multiplier {m : (ι → ℝ) → ℝ} (hm : Measurable m) {C : ℝ}
    (hC : ∀ ξ, |m ξ| ≤ C) (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Integrable fun ξ : EuclideanSpace ℝ ι => (m (fun i => ξ i) : ℂ) * 𝓕 f ξ := by
  have h1 : Measurable fun ξ : EuclideanSpace ℝ ι => fun i => ξ i := by fun_prop
  have h2 : Integrable fun ξ : EuclideanSpace ℝ ι => 𝓕 f ξ :=
    (𝓕 f : 𝓢(EuclideanSpace ℝ ι, ℂ)).integrable
  refine h2.bdd_mul (c := C) ((Complex.measurable_ofReal.comp (hm.comp h1)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ξ => by simpa using hC _

/-- The point all of whose coordinates are `1 / 2`. -/
noncomputable def centre (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ => 1 / 2

/-- The diagonal direction in the plane of the variables `i₀`, `j₀`. -/
noncomputable def diagDir (i₀ j₀ : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => if i = i₀ ∨ i = j₀ then 1 else 0

/-- A smooth cut-off function supported in the open unit cube. -/
noncomputable def cubeBump (ι : Type*) [Fintype ι] : ContDiffBump (centre ι) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

omit [DecidableEq ι] in
theorem cubeBump_ne_zero {ξ : EuclideanSpace ℝ ι} (h : cubeBump ι ξ ≠ 0) (i : ι) :
    0 < ξ i ∧ ξ i < 1 := by
  have h0 : ξ ∈ Metric.ball (centre ι) (cubeBump ι).rOut := by
    rw [← (cubeBump ι).support_eq]; exact h
  have h1 : ξ ∈ Metric.ball (centre ι) (1 / 4) := h0
  rw [Metric.mem_ball, dist_eq_norm] at h1
  have h2 := (EuclideanSpace.norm_eq (ξ - centre ι)) ▸ h1
  have h3 := (PiLp.norm_apply_le (ξ - centre ι) i).trans_lt h1
  rw [Real.norm_eq_abs, abs_lt] at h3
  simp only [PiLp.sub_apply, centre] at h3
  constructor <;> linarith [h3.1, h3.2]

/-- The Fourier transform of the test function: translates of the cut-off function along the
diagonal, with coefficients `c k`. -/
noncomputable def testHat (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  ∑ k ∈ Finset.range N, c k * (cubeBump ι (ξ - (k : ℝ) • diagDir i₀ j₀) : ℂ)

theorem contDiff_testHat (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) : ContDiff ℝ ∞ (testHat i₀ j₀ c N) := by
  refine ContDiff.sum fun k _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
  exact (cubeBump ι).contDiff.comp (contDiff_id.sub contDiff_const)

theorem hasCompactSupport_testHat (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) :
    HasCompactSupport (testHat i₀ j₀ c N) := by
  induction N with
  | zero =>
    have : testHat i₀ j₀ c 0 = 0 := by funext ξ; simp [testHat]
    rw [this]; exact HasCompactSupport.zero
  | succ N ih =>
    have : testHat i₀ j₀ c (N + 1) = testHat i₀ j₀ c N +
        fun ξ => c N * (cubeBump ι (ξ - (N : ℝ) • diagDir i₀ j₀) : ℂ) := by
      funext ξ; simp [testHat, Finset.sum_range_succ]
    rw [this]
    refine ih.add (HasCompactSupport.mul_left ?_)
    exact ((cubeBump ι).hasCompactSupport.comp_homeomorph
      (Homeomorph.subRight ((N : ℝ) • diagDir i₀ j₀))).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

/-- The test function. -/
noncomputable def testFn (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  𝓕⁻ ((hasCompactSupport_testHat i₀ j₀ c N).toSchwartzMap (contDiff_testHat i₀ j₀ c N))

theorem fourier_testFn (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) :
    𝓕 (testFn i₀ j₀ c N : EuclideanSpace ℝ ι → ℂ) = testHat i₀ j₀ c N := by
  rw [← SchwartzMap.fourier_coe, testFn, FourierTransform.fourier_fourierInv_eq]; rfl

theorem testFn_eq (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) :
    (testFn i₀ j₀ c N : EuclideanSpace ℝ ι → ℂ) = 𝓕⁻ (testHat i₀ j₀ c N) := by
  rw [testFn, SchwartzMap.fourierInv_coe]; rfl

omit [DecidableEq ι] in
theorem hasCompactSupport_cubeBump :
    HasCompactSupport fun ξ : EuclideanSpace ℝ ι => (cubeBump ι ξ : ℂ) :=
  (cubeBump ι).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

/-- The inverse Fourier transform of the cut-off function. -/
noncomputable def envelope (ι : Type*) [Fintype ι] : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  𝓕⁻ (hasCompactSupport_cubeBump.toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (cubeBump ι).contDiff))

omit [DecidableEq ι] in
theorem envelope_apply (x : EuclideanSpace ℝ ι) :
    envelope ι x = 𝓕⁻ (fun ξ : EuclideanSpace ℝ ι => (cubeBump ι ξ : ℂ)) x := by
  rw [envelope, SchwartzMap.fourierInv_coe]; rfl

omit [DecidableEq ι] in
theorem envelope_ne_zero : ∃ x, envelope ι x ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : envelope ι = 0 := by ext x; exact h x
  have h1 := congrArg (fun f => 𝓕 f) h0
  simp only [envelope, FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_zero] at h1
  have h2 := congrArg (fun f : 𝓢(EuclideanSpace ℝ ι, ℂ) => f (centre ι)) h1
  have h3 : (cubeBump ι (centre ι) : ℂ) = 0 := h2
  rw [(cubeBump ι).one_of_mem_closedBall (Metric.mem_closedBall_self (cubeBump ι).rIn_pos.le)] at h3
  simp at h3

/-- The test function is a trigonometric polynomial in the diagonal variable times a fixed
envelope. -/
theorem testFn_apply (i₀ j₀ : ι) (c : ℕ → ℂ) (N : ℕ) (x : EuclideanSpace ℝ ι) :
    testFn i₀ j₀ c N x =
      (∑ k ∈ Finset.range N, c k * chr (k * ⟪diagDir i₀ j₀, x⟫)) * envelope ι x := by
  have hint : ∀ w : EuclideanSpace ℝ ι, Integrable fun ξ : EuclideanSpace ℝ ι =>
      Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) • (cubeBump ι (ξ - w) : ℂ) := by
    intro w
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have h1 : Continuous fun ξ : EuclideanSpace ℝ ι => cubeBump ι (ξ - w) :=
        (cubeBump ι).continuous.comp (continuous_id.sub continuous_const)
      fun_prop
    · refine ((cubeBump ι).hasCompactSupport.comp_homeomorph
        (Homeomorph.subRight w)).mono fun ξ hξ hz => hξ ?_
      have hz' : cubeBump ι (ξ - w) = 0 := hz
      simp [hz']
  have htr : ∀ w : EuclideanSpace ℝ ι, ∫ ξ : EuclideanSpace ℝ ι,
      Complex.exp ((2 * Real.pi * ⟪ξ, x⟫ : ℝ) * Complex.I) • (cubeBump ι (ξ - w) : ℂ) =
      chr ⟪w, x⟫ * envelope ι x := by
    intro w
    rw [← integral_add_right_eq_self _ w, envelope_apply, Real.fourierInv_eq', ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [add_sub_cancel_right, smul_eq_mul, chr, inner_add_left]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [testFn_eq, Real.fourierInv_eq']
  simp only [testHat, Finset.smul_sum]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_smul_comm] using (hint ((k : ℝ) • diagDir i₀ j₀)).const_mul (c k),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← mul_smul_comm]
  rw [integral_const_mul, htr, real_inner_smul_left]
  ring

/-- The multiplier acts on the test functions by multiplication of the coefficients. -/
theorem multiplier_testFn {i₀ j₀ : ι} (c : ℕ → ℂ) (N : ℕ) :
    multiplier (diagSymbol i₀ j₀) (testFn i₀ j₀ c N) =
      testFn i₀ j₀ (fun k => (shapiro k : ℂ) * c k) N := by
  rw [multiplier, SchwartzMap.fourier_coe, fourier_testFn, testFn_eq]
  congr 1
  funext ξ
  simp only [testHat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : cubeBump ι (ξ - (k : ℝ) • diagDir i₀ j₀) = 0
  · simp [h]
  · have h1 := cubeBump_ne_zero h i₀
    have h2 := cubeBump_ne_zero h j₀
    simp only [PiLp.sub_apply, PiLp.smul_apply, diagDir, true_or, or_true, ite_true, smul_eq_mul,
      mul_one] at h1 h2
    have e1 : ⌊ξ i₀⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h1.1, h1.2]
    have e2 : ⌊ξ j₀⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [h2.1, h2.2]
    have h0 : 0 ≤ ξ i₀ := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith [h1.1]
    have h3 : diagSymbol i₀ j₀ (fun i => ξ i) = shapiro k := by
      simp only [diagSymbol]
      rw [ite_eq_left ⟨h0, by rw [e1, e2]⟩, e1]; simp
    rw [h3]; ring

/-- The test functions with coefficients `w k e(-k θ)`. -/
noncomputable def shiftFn (i₀ j₀ : ι) (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
  testFn i₀ j₀ (fun k => (w k : ℂ) * chr (k * -θ)) N

theorem norm_shiftFn (i₀ j₀ : ι) (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) (x : EuclideanSpace ℝ ι) :
    ‖shiftFn i₀ j₀ w N θ x‖ = ‖trig w N (⟪diagDir i₀ j₀, x⟫ - θ)‖ * ‖envelope ι x‖ := by
  rw [shiftFn, testFn_apply, norm_mul, trig]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← chr_natCast_mul, mul_assoc, ← chr_add]
  congr 2; ring

theorem multiplier_shiftFn (i₀ j₀ : ι) (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    multiplier (diagSymbol i₀ j₀) (shiftFn i₀ j₀ w N θ) =
      shiftFn i₀ j₀ (fun k => shapiro k * w k) N θ := by
  rw [shiftFn, multiplier_testFn, shiftFn]
  congr 2
  funext k; push_cast; ring

/-- The average over `θ` of the `p`-th powers of the norms of the test functions. -/
theorem lintegral_shiftFn {p : ℝ} (hp : 0 ≤ p) (i₀ j₀ : ι) (w : ℕ → ℝ) (N : ℕ) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ‖shiftFn i₀ j₀ w N θ x‖ₑ ^ p =
      ENNReal.ofReal (pMean p w N) * ∫⁻ x, ‖envelope ι x‖ₑ ^ p := by
  have e1 : ∀ θ x, ‖shiftFn i₀ j₀ w N θ x‖ₑ ^ p =
      ENNReal.ofReal (‖trig w N (⟪diagDir i₀ j₀, x⟫ - θ)‖ ^ p) * ‖envelope ι x‖ₑ ^ p := by
    intro θ x
    rw [← ofReal_norm, norm_shiftFn, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (envelope ι x),
      ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
  simp_rw [e1]
  have hc : Continuous fun z : ℝ × EuclideanSpace ℝ ι =>
      ‖trig w N (⟪diagDir i₀ j₀, z.2⟫ - z.1)‖ ^ p :=
    (continuous_trig_rpow hp w N).comp (by fun_prop)
  have he : Measurable fun x => ‖envelope ι x‖ₑ ^ p :=
    (envelope ι).continuous.measurable.eNorm.pow_const p
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_const_mul _ he]
    refine lintegral_congr fun x => ?_
    rw [lintegral_mul_const _ (by
      exact (hc.comp (Continuous.prodMk_left x)).measurable.ennreal_ofReal)]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le zero_le_one, pMean_shift]
    · exact ((hc.comp (Continuous.prodMk_left x)).integrableOn_Icc (a := 0) (b := 1)).mono_set
        Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall fun θ => by positivity
  · exact (hc.measurable.ennreal_ofReal.mul (he.comp measurable_snd)).aemeasurable

omit [DecidableEq ι] in
theorem lintegral_envelope_ne_zero {p : ℝ} : ∫⁻ x, ‖envelope ι x‖ₑ ^ p ≠ 0 := by
  obtain ⟨x, hx⟩ := envelope_ne_zero (ι := ι)
  have hc : Continuous fun x => ‖envelope ι x‖ₑ ^ p :=
    ENNReal.continuous_rpow_const.comp (envelope ι).continuous.eNorm
  intro h
  rw [lintegral_eq_zero_iff hc.measurable] at h
  have h1 := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 h
  have h2 : ‖envelope ι x‖ₑ ^ p = 0 := congrFun h1 x
  rcases ENNReal.rpow_eq_zero_iff.1 h2 with ⟨h3, _⟩ | ⟨h3, _⟩
  · exact hx (eNorm_eq_zero.1 h3)
  · exact eNorm_ne_top h3

omit [DecidableEq ι] in
theorem lintegral_envelope_ne_top {p : ℝ} (hp : 1 ≤ p) : ∫⁻ x, ‖envelope ι x‖ₑ ^ p ≠ ⊤ := by
  have h := ((envelope ι).memLp (ENNReal.ofReal p) (volume)).eLpNorm_lt_top
  have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal p)
    (by simpa using by linarith) ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by linarith)] at h1
  exact h1.ne

/-- A bound for the multiplier on `L^p` implies a comparison of the `L^p`-means of two trigonometric
polynomials. -/
theorem pMean_le_of_bounded {p : ℝ} (hp : 1 ≤ p) (i₀ j₀ : ι) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ), eLpNorm (multiplier (diagSymbol i₀ j₀) f)
      (ENNReal.ofReal p) volume ≤ C * eLpNorm f (ENNReal.ofReal p) volume) (w : ℕ → ℝ) (N : ℕ) :
    pMean p (fun k => shapiro k * w k) N ≤ (C ^ p).toReal * pMean p w N := by
  have hp0 : 0 < p := by linarith
  have hCp : C ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hC
  have h1 : ∀ θ, ∫⁻ x, ‖shiftFn i₀ j₀ (fun k => shapiro k * w k) N θ x‖ₑ ^ p ≤
      C ^ p * ∫⁻ x, ‖shiftFn i₀ j₀ w N θ x‖ₑ ^ p := by
    intro θ
    have h2 := h (shiftFn i₀ j₀ w N θ)
    rw [multiplier_shiftFn, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
      ENNReal.ofReal_ne_top, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at h2
    have h3 := ENNReal.rpow_le_rpow h2 hp0.le
    rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h3
    all_goals exact (shiftFn i₀ j₀ _ N θ).continuous.aestronglyMeasurable
  have h4 := lintegral_mono (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) h1
  rw [lintegral_const_mul' _ _ hCp, lintegral_shiftFn hp0.le, lintegral_shiftFn hp0.le,
    ← mul_assoc, ENNReal.mul_le_mul_iff_left (lintegral_envelope_ne_zero (p := p))
      (lintegral_envelope_ne_top hp)] at h4
  have h5 : 0 ≤ pMean p w N := intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hCp ENNReal.ofReal_ne_top) h4
  have h7 : 0 ≤ pMean p (fun k => shapiro k * w k) N :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h5, ENNReal.toReal_ofReal h7] at h6

theorem two_pow_rpow_unbounded {γ : ℝ} (hγ : 0 < γ) (K : ℝ) : ∃ n : ℕ, K < ((2 : ℝ) ^ n) ^ γ := by
  have h := (tendsto_rpow_atTop hγ).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  exact (h.eventually_gt_atTop K).exists

/-- **Bounded variation in each variable separately does not suffice.** The symbol `diagSymbol` is
not a Fourier multiplier of `L^p(ℝ^d)` if `1 ≤ p < ∞` and `p ≠ 2`. For `i₀ ≠ j₀` it has variation at
most `2` on every line parallel to a coordinate axis, by `diagSymbol_line_variation`. The present
statement does not need `i₀ ≠ j₀`; for `i₀ = j₀` the symbol is a function of one variable, with
infinite variation, and the bound on lines fails. -/
theorem diagSymbol_not_multiplier (i₀ j₀ : ι) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≠ 2) :
    ¬ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : 𝓢(EuclideanSpace ℝ ι, ℂ),
      eLpNorm (multiplier (diagSymbol i₀ j₀) f) (ENNReal.ofReal p) volume ≤
        C * eLpNorm f (ENNReal.ofReal p) volume := by
  rintro ⟨C, hC, h⟩
  have hp0 : 0 < p := by linarith
  set K := (C ^ p).toReal with hK
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have key := pMean_le_of_bounded hp i₀ j₀ hC h
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · set a := (p / 2 + 1) / 2 with ha
    obtain ⟨n, hn⟩ := two_pow_rpow_unbounded (γ := a - p / 2) (by rw [ha]; linarith)
      (2 * (K * (2 / (1 - a))))
    have h1 := key (fun _ => 1) (2 ^ n)
    simp only [mul_one] at h1
    have h2 := le_pMean_shapiro hp0.le n
    have h3 := pMean_dirichlet_le (p := p) (a := a) (by positivity) (by rw [ha]; linarith)
      (by rw [ha]; linarith) (N := 2 ^ n) Nat.one_le_two_pow
    push_cast at h3
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have h4 : ((2 : ℝ) ^ n) ^ (p / 2) = ((2 : ℝ) ^ n) ^ (p - a) * ((2 : ℝ) ^ n) ^ (a - p / 2) := by
      rw [← Real.rpow_add hN]; congr 1; ring
    have h5 := mul_le_mul_of_nonneg_left h3 hK0
    have h6 : 0 < ((2 : ℝ) ^ n) ^ (p - a) := by positivity
    have h7 := mul_lt_mul_of_pos_left hn h6
    rw [← h4] at h7
    nlinarith
  · obtain ⟨n, hn⟩ := two_pow_rpow_unbounded (γ := p / 2 - 1) (by linarith)
      (K * 2 ^ (p / 2) * (2 ^ p * 8))
    have h1 := key shapiro (2 ^ n)
    have hsq : (fun k => shapiro k * shapiro k) = fun _ => (1 : ℝ) := by
      funext k; rw [← abs_mul_abs_self, abs_shapiro, mul_one]
    rw [hsq] at h1
    have h2 := le_pMean_dirichlet hp0.le (N := 2 ^ n) Nat.one_le_two_pow
    have h3 := mul_le_mul_of_nonneg_left (pMean_shapiro_le hp0.le n) hK0
    push_cast at h2
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    have h4 := (h2.trans h1).trans h3
    rw [Real.div_rpow hN.le (by norm_num), Real.mul_rpow (by norm_num) hN.le] at h4
    have h5 : ((2 : ℝ) ^ n) ^ p = ((2 : ℝ) ^ n) ^ (p / 2) * (((2 : ℝ) ^ n) ^ (p / 2 - 1) * 2 ^ n) := by
      rw [← Real.rpow_add_one hN.ne', ← Real.rpow_add hN]; congr 1; ring
    have h6 : 0 < ((2 : ℝ) ^ n) ^ (p / 2) := by positivity
    have h7 : (0 : ℝ) < 2 ^ p := by positivity
    have h8 : ((2 : ℝ) ^ n) ^ p / 2 ^ p * (1 / (8 * 2 ^ n)) =
        ((2 : ℝ) ^ n) ^ (p / 2) * (((2 : ℝ) ^ n) ^ (p / 2 - 1) / (2 ^ p * 8)) := by
      rw [h5]; field_simp
    rw [h8] at h4
    have h9 : ((2 : ℝ) ^ n) ^ (p / 2 - 1) / (2 ^ p * 8) ≤ K * 2 ^ (p / 2) := by
      refine le_of_mul_le_mul_left ?_ h6
      calc _ ≤ _ := h4
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)] at h9
    exact absurd hn (not_lt.2 h9)

end MultidimSVariation
