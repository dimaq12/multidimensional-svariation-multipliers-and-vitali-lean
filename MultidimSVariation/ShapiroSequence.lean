import Mathlib

/-!
# The Rudin-Shapiro sequence and `L^p`-means of two trigonometric polynomials
-/

open scoped BigOperators ENNReal
open MeasureTheory

namespace MultidimSVariation

/-- The Rudin-Shapiro sequence: `r (2 k) = r k` and `r (2 k + 1) = (-1) ^ k r k`. -/
def shapiro (n : ℕ) : ℝ :=
  if h : n = 0 then 1 else (if n % 2 = 1 then (-1) ^ (n / 2) else 1) * shapiro (n / 2)
decreasing_by omega

theorem shapiro_two_mul (k : ℕ) : shapiro (2 * k) = shapiro k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · rw [shapiro, dite_eq_right (by omega), ite_eq_right (by omega), one_mul, Nat.mul_div_cancel_left _ (by omega)]

theorem shapiro_two_mul_add_one (k : ℕ) : shapiro (2 * k + 1) = (-1) ^ k * shapiro k := by
  rw [shapiro, dite_eq_right (by omega), ite_eq_left (by omega), show (2 * k + 1) / 2 = k by omega]

theorem abs_shapiro (n : ℕ) : |shapiro n| = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [shapiro]
    split_ifs with h h'
    · simp
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact ih _ (by omega)
    · rw [one_mul]; exact ih _ (by omega)

/-- The character `e(t) = exp(2 π i t)`. -/
noncomputable def chr (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem norm_chr (t : ℝ) : ‖chr t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem chr_add (s t : ℝ) : chr (s + t) = chr s * chr t := by
  rw [chr, chr, chr, ← Complex.exp_add]; congr 1; push_cast; ring

theorem chr_natCast_mul (k : ℕ) (t : ℝ) : chr (k * t) = chr t ^ k := by
  rw [chr, chr, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem chr_one : chr 1 = 1 := by
  rw [chr]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring

theorem chr_half : chr (1 / 2) = -1 := by
  rw [chr]; convert Complex.exp_pi_mul_I using 2; push_cast; ring

theorem continuous_chr : Continuous chr := by unfold chr; fun_prop

/-- The trigonometric polynomial with coefficients `w k`, `k < N`. -/
noncomputable def trig (w : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range N, (w k : ℂ) * chr t ^ k

theorem continuous_trig (w : ℕ → ℝ) (N : ℕ) : Continuous (trig w N) := by
  unfold trig; have := continuous_chr; fun_prop

theorem trig_periodic (w : ℕ → ℝ) (N : ℕ) : Function.Periodic (trig w N) 1 := by
  intro t; simp only [trig, chr_add, chr_one, mul_one]

theorem sum_range_two_mul' {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), g k = ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- The parallelogram identity for the Rudin-Shapiro polynomials. -/
theorem shapiro_parallelogram (n : ℕ) : ∀ z : ℂ, ‖z‖ = 1 →
    ‖∑ k ∈ Finset.range (2 ^ n), (shapiro k : ℂ) * z ^ k‖ ^ 2 +
      ‖∑ k ∈ Finset.range (2 ^ n), (shapiro k : ℂ) * (-z) ^ k‖ ^ 2 = 2 * 2 ^ n := by
  induction n with
  | zero =>
    intro z _
    have h0 : shapiro 0 = 1 := by unfold shapiro; simp
    simp [h0]
    norm_num
  | succ n ih =>
    intro z hz
    set A := ∑ k ∈ Finset.range (2 ^ n), (shapiro k : ℂ) * (z ^ 2) ^ k with hA
    set B := ∑ k ∈ Finset.range (2 ^ n), (shapiro k : ℂ) * (-z ^ 2) ^ k with hB
    have h1 : ∑ k ∈ Finset.range (2 ^ (n + 1)), (shapiro k : ℂ) * z ^ k = A + z * B := by
      rw [pow_succ', sum_range_two_mul', hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [shapiro_two_mul, shapiro_two_mul_add_one, neg_pow, ← pow_mul, pow_succ, pow_mul]
      push_cast; ring
    have h2 : ∑ k ∈ Finset.range (2 ^ (n + 1)), (shapiro k : ℂ) * (-z) ^ k = A - z * B := by
      rw [pow_succ', sum_range_two_mul', hA, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [shapiro_two_mul, shapiro_two_mul_add_one, neg_pow (z ^ 2), pow_succ, pow_mul,
        neg_sq]
      push_cast; ring
    have h3 := parallelogram_law_with_norm ℝ A (z * B)
    have h4 := ih (z ^ 2) (by simp [hz])
    rw [norm_mul, hz, one_mul] at h3
    rw [← hA, ← hB] at h4
    rw [h1, h2, pow_succ (2 : ℝ) n]
    linarith

theorem norm_trig_shapiro_sq_le (n : ℕ) (t : ℝ) : ‖trig shapiro (2 ^ n) t‖ ^ 2 ≤ 2 * 2 ^ n := by
  have := shapiro_parallelogram n (chr t) (norm_chr t)
  rw [trig]; nlinarith [sq_nonneg ‖∑ k ∈ Finset.range (2 ^ n), (shapiro k : ℂ) * (-chr t) ^ k‖]

theorem trig_shapiro_shift (n : ℕ) (t : ℝ) :
    ‖trig shapiro (2 ^ n) t‖ ^ 2 + ‖trig shapiro (2 ^ n) (t + 1 / 2)‖ ^ 2 = 2 * 2 ^ n := by
  have := shapiro_parallelogram n (chr t) (norm_chr t)
  simpa only [trig, chr_add, chr_half, mul_neg_one] using this

/-- The mean of order `p` of a trigonometric polynomial over a period. -/
noncomputable def pMean (p : ℝ) (w : ℕ → ℝ) (N : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, ‖trig w N t‖ ^ p

theorem continuous_trig_rpow {p : ℝ} (hp : 0 ≤ p) (w : ℕ → ℝ) (N : ℕ) :
    Continuous fun t => ‖trig w N t‖ ^ p :=
  (continuous_trig w N).norm.rpow_const fun _ => Or.inr hp

theorem pMean_shift (p : ℝ) (w : ℕ → ℝ) (N : ℕ) (u : ℝ) :
    ∫ θ in (0 : ℝ)..1, ‖trig w N (u - θ)‖ ^ p = pMean p w N := by
  have hper : Function.Periodic (fun t => ‖trig w N t‖ ^ p) 1 := fun t => by
    simp only [trig_periodic w N t]
  rw [intervalIntegral.integral_comp_sub_left (fun t => ‖trig w N t‖ ^ p) u, sub_zero, pMean]
  have := hper.intervalIntegral_add_eq (u - 1) 0
  rwa [sub_add_cancel, zero_add] at this

theorem pMean_shapiro_le {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    pMean p shapiro (2 ^ n) ≤ (2 * 2 ^ n) ^ (p / 2) := by
  have h : ∀ t, ‖trig shapiro (2 ^ n) t‖ ^ p ≤ (2 * 2 ^ n) ^ (p / 2) := by
    intro t
    have := Real.rpow_le_rpow (by positivity) (norm_trig_shapiro_sq_le n t)
      (show 0 ≤ p / 2 by positivity)
    rwa [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
      mul_div_cancel₀ _ (two_ne_zero)] at this
  have := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((continuous_trig_rpow hp shapiro (2 ^ n)).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := (2 * 2 ^ n : ℝ) ^ (p / 2))) fun t _ => h t
  simpa [pMean] using this

theorem le_pMean_shapiro {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ (p / 2) / 2 ≤ pMean p shapiro (2 ^ n) := by
  have hc := continuous_trig_rpow hp shapiro (2 ^ n)
  have h : ∀ t, ((2 : ℝ) ^ n) ^ (p / 2) ≤
      ‖trig shapiro (2 ^ n) t‖ ^ p + ‖trig shapiro (2 ^ n) (t + 1 / 2)‖ ^ p := by
    intro t
    have key : ∀ v : ℂ, (2 : ℝ) ^ n ≤ ‖v‖ ^ 2 → ((2 : ℝ) ^ n) ^ (p / 2) ≤ ‖v‖ ^ p := by
      intro v hv
      have := Real.rpow_le_rpow (by positivity) hv (show 0 ≤ p / 2 by positivity)
      rwa [← Real.rpow_natCast ‖_‖ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ _ (two_ne_zero)] at this
    have h1 := trig_shapiro_shift n t
    have h2 : 0 ≤ ‖trig shapiro (2 ^ n) t‖ ^ p := by positivity
    have h3 : 0 ≤ ‖trig shapiro (2 ^ n) (t + 1 / 2)‖ ^ p := by positivity
    by_cases h4 : (2 : ℝ) ^ n ≤ ‖trig shapiro (2 ^ n) t‖ ^ 2
    · linarith [key _ h4]
    · linarith [key (trig shapiro (2 ^ n) (t + 1 / 2)) (by linarith)]
  have h5 : ∫ t in (0 : ℝ)..1, ‖trig shapiro (2 ^ n) (t + 1 / 2)‖ ^ p =
      pMean p shapiro (2 ^ n) := by
    have hper : Function.Periodic (fun t => ‖trig shapiro (2 ^ n) t‖ ^ p) 1 := fun t => by
      simp only [trig_periodic shapiro (2 ^ n) t]
    rw [intervalIntegral.integral_comp_add_right (fun t => ‖trig shapiro (2 ^ n) t‖ ^ p), pMean,
      zero_add, add_comm (1 : ℝ)]
    have := hper.intervalIntegral_add_eq (1 / 2) 0
    rwa [zero_add] at this
  have h6 := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (intervalIntegrable_const (c := ((2 : ℝ) ^ n) ^ (p / 2)))
    ((hc.add (hc.comp (continuous_add_const (1 / 2)))).intervalIntegrable 0 1) fun t _ => h t
  have h7 := intervalIntegral.integral_add (μ := volume) (hc.intervalIntegrable 0 1)
    ((hc.comp (continuous_add_const (1 / 2))).intervalIntegrable 0 1)
  simp only [Function.comp_def, Pi.add_apply] at h6 h7
  rw [h7, h5, intervalIntegral.integral_const, sub_zero, one_smul] at h6
  rw [← pMean] at h6
  linarith

/-- Lower bound for the Dirichlet sum near the origin. -/
theorem half_le_norm_dirichlet (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t * (8 * N) ≤ 1) :
    (N : ℝ) / 2 ≤ ‖trig (fun _ => 1) N t‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [trig, Complex.re_sum]
  have h : ∀ k ∈ Finset.range N, (1 / 2 : ℝ) ≤ (((1 : ℝ) : ℂ) * chr t ^ k).re := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    rw [Complex.ofReal_one, one_mul, ← chr_natCast_mul, chr, Complex.exp_ofReal_mul_I_re]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (k * t))
    have h2 : 0 ≤ (k : ℝ) * t := by positivity
    have h3 : (k : ℝ) * t ≤ 1 / 8 := by nlinarith
    have h4 : 2 * Real.pi * (k * t) ≤ 1 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have h5 : 0 ≤ 2 * Real.pi * (k * t) := by positivity
    nlinarith
  calc (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

theorem le_pMean_dirichlet {p : ℝ} (hp : 0 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) / 2) ^ p * (1 / (8 * N)) ≤ pMean p (fun _ => 1) N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hc := continuous_trig_rpow hp (fun _ => 1) N
  have h0 : (0 : ℝ) ≤ 1 / (8 * N) := by positivity
  have h1 : 1 / (8 * N : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 := intervalIntegral.integral_mono_on (μ := volume) h0
    (intervalIntegrable_const (c := ((N : ℝ) / 2) ^ p)) (hc.intervalIntegrable _ _) fun t ht =>
      Real.rpow_le_rpow (by positivity) (half_le_norm_dirichlet N ht.1
        (by have := ht.2; rwa [le_div_iff₀ (by positivity)] at this)) hp
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (1 / (8 * N))) (hc.intervalIntegrable (1 / (8 * N)) 1)
  have h4 : 0 ≤ ∫ t in (1 / (8 * N : ℝ))..1, ‖trig (fun _ => 1) N t‖ ^ p :=
    intervalIntegral.integral_nonneg h1 fun t _ => by positivity
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h2
  rw [pMean, ← h3]; linarith

/-- Upper bound for the Dirichlet sum away from the integers. -/
theorem norm_dirichlet_mul_le (N : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ‖trig (fun _ => 1) N t‖ * min t (1 - t) ≤ 1 := by
  have hgeom : (chr t - 1) * trig (fun _ => 1) N t = chr t ^ N - 1 := by
    simp only [trig, Complex.ofReal_one, one_mul]
    exact mul_geom_sum _ _
  have h2 : ‖chr t - 1‖ * ‖trig (fun _ => 1) N t‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_chr, one_pow, norm_one]; norm_num
  have h3 : ‖chr t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    have := Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * t)
    rw [mul_comm Complex.I] at this
    rw [chr, this, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    congr 3; ring
  have h4 : min t (1 - t) ≤ |Real.sin (Real.pi * t)| := by
    refine le_trans ?_ (le_abs_self _)
    have hpi := Real.pi_pos
    rcases le_total t (1 / 2) with h | h
    · have h5 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
      have h6 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
      rw [h6] at h5
      exact (min_le_left _ _).trans (by linarith)
    · have h5 := Real.mul_le_sin (x := Real.pi * (1 - t)) (by nlinarith) (by nlinarith)
      have h6 : 2 / Real.pi * (Real.pi * (1 - t)) = 2 * (1 - t) := by field_simp
      have h7 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rw [h6, h7] at h5
      exact (min_le_right _ _).trans (by linarith)
  rw [h3] at h2
  nlinarith [norm_nonneg (trig (fun _ => 1) N t)]

theorem norm_dirichlet_le (N : ℕ) (t : ℝ) : ‖trig (fun _ => 1) N t‖ ≤ N := by
  rw [trig]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_chr]

/-- Upper bound for the means of the Dirichlet sum by a power of `N` that can be chosen arbitrarily
close to `p - 1`. -/
theorem pMean_dirichlet_le {p a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hap : a ≤ p) {N : ℕ}
    (hN : 1 ≤ N) : pMean p (fun _ => 1) N ≤ (N : ℝ) ^ (p - a) * (2 / (1 - a)) := by
  have hp : 0 ≤ p := ha0.le.trans hap
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have i1 : IntervalIntegrable (fun t : ℝ => t ^ (-a)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-a)) volume 0 1 := by
    have := (i1.comp_sub_left 1).symm
    simpa using this
  have e1 : ∫ t in (0 : ℝ)..1, t ^ (-a) = 1 / (1 - a) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero]
    congr 1; ring
  have e2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (-a) = 1 / (1 - a) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t : ℝ => t ^ (-a)) (1 : ℝ)
    rw [this]; simpa using e1
  have key : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖trig (fun _ => 1) N t‖ ^ p ≤
      (N : ℝ) ^ (p - a) * (t ^ (-a) + (1 - t) ^ (-a)) := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    set D := ‖trig (fun _ => 1) N t‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    have hmin : 0 < min t (1 - t) := lt_min ht.1 ht1
    have h1 : D ^ a ≤ min t (1 - t) ^ (-a) := by
      rw [Real.rpow_neg hmin.le, ← Real.inv_rpow hmin.le]
      refine Real.rpow_le_rpow hD0 ?_ ha0.le
      rw [← one_div, le_div_iff₀ hmin]
      exact norm_dirichlet_mul_le N ht.1.le ht.2.le
    have h2 : min t (1 - t) ^ (-a) ≤ t ^ (-a) + (1 - t) ^ (-a) := by
      have := Real.rpow_nonneg ht.1.le (-a)
      have := Real.rpow_nonneg ht1.le (-a)
      rcases min_choice t (1 - t) with h | h <;> rw [h] <;> linarith
    calc D ^ p = D ^ (p - a) * D ^ a := by
          rcases hD0.eq_or_lt with h | h
          · rw [← h, Real.zero_rpow ha0.ne', mul_zero, Real.zero_rpow (by linarith)]
          · rw [← Real.rpow_add h]; congr 1; ring
      _ ≤ _ := by
          gcongr
          · exact norm_dirichlet_le N t
          · exact h1.trans h2
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
    ((continuous_trig_rpow hp (fun _ => 1) N).intervalIntegrable 0 1)
    ((i1.add i2).const_mul ((N : ℝ) ^ (p - a))) key
  rw [pMean]
  refine h.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have := intervalIntegral.integral_add i1 i2
  rw [e1, e2] at this
  exact this.trans (by ring)

end MultidimSVariation
