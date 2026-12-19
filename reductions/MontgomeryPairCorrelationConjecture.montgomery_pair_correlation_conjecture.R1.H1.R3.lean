import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

-- Reduction MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1.R3 of step MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.lean (via LTS Wiki)
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
open MontgomeryPairCorrelationConjecture Filter MeasureTheory Set

/-- Cesàro asymptotic for each fixed subunit interval of spacings.
The factor 1/2 comes from integrating the main term t log t. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ a b : ℚ, 0 < a → a < b → b ≤ 1 →
    Tendsto (fun T : ℝ ↦ (∫ t in (2:ℝ)..T, (zetaPairCorrelationCount t a b : ℝ)) /
        (T * (T / (2 * Real.pi) * Real.log T)))
      atTop (nhds ((∫ u in (a:ℝ)..(b:ℝ), guePairKernel u) / 2))

/-- No positive proportion of close pairs is concentrated at the top height.
Only an upper bound is requested, with no prescribed rate as c approaches 1. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    ∀ᶠ T : ℝ in atTop,
      ((∑ᶠ y ∈ Ioc 0 T, zetaCriticalZeroMultiplicity y *
        Complex.zeroCountOn riemannZeta
          {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc (c*T) T ∧
            0 < z.im - y ∧ z.im - y ≤ 2 * Real.pi / Real.log T}) : ℕ) /
        (T / (2 * Real.pi) * Real.log T) < ε

lemma positive_mass {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < ∫ u in a..b, guePairKernel u := by
  refine intervalIntegral.integral_pos hab guePairKernel_continuous.continuousOn
    (fun x _ ↦ (guePairKernel_even_and_mem_Icc x).2.1) ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
  have hp : 0 < Real.pi * a := by positivity
  unfold guePairKernel
  rw [sub_pos, Real.sinc_of_ne_zero hp.ne', div_pow, div_lt_one (by positivity)]
  exact Real.sin_sq_lt_sq hp.ne'

/-- The limit in H1 is strictly positive, hence every sufficiently long integral
is nonzero. Restrict one such interval to get integrability on any finite window. -/
lemma mean_integrable (hmean : H1) (hr : RiemannHypothesis) {a b : ℚ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (T : ℝ) (ht : 2 ≤ T) :
    IntervalIntegrable (fun t ↦ (zetaPairCorrelationCount t a b : ℝ)) volume 2 T := by
  have hp := positive_mass (show 0 < (a:ℝ) by exact_mod_cast ha)
    (show (a:ℝ) < (b:ℝ) by exact_mod_cast hab)
  obtain ⟨U, hU, hTU⟩ := (((hmean hr a b ha hab hb).eventually_ne
    (half_pos hp).ne').and (eventually_ge_atTop T)).exists
  have hn : (∫ t in (2:ℝ)..U, (zetaPairCorrelationCount t a b : ℝ)) ≠ 0 := by
    intro hz
    exact hU (by rw [hz, zero_div])
  apply (intervalIntegral.intervalIntegrable_of_integral_ne_zero hn).mono_set
  rw [uIcc_of_le ht, uIcc_of_le (ht.trans hTU)]
  exact Icc_subset_Icc_right hTU

lemma extend_count {s T a b : ℝ} (hs : 1 < s) (hst : s ≤ T) (ha : 0 < a) :
    zetaPairCorrelationCount s a b =
      ∑ᶠ y ∈ Ioc 0 T, zetaCriticalZeroMultiplicity y *
        Complex.zeroCountOn riemannZeta
          {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc 0 s ∧
            2 * Real.pi * a / Real.log s ≤ z.im - y ∧
            z.im - y ≤ 2 * Real.pi * b / Real.log s} := by
  unfold zetaPairCorrelationCount
  apply finsum_mem_inter_support_eq'
  intro y hy
  refine ⟨fun h ↦ Ioc_subset_Ioc_right hst h, fun h ↦ ⟨h.1, ?_⟩⟩
  by_contra! hys
  have hp : 0 < 2 * Real.pi * a / Real.log s := by
    have := Real.log_pos hs
    positivity
  have hzero : {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc 0 s ∧
      2 * Real.pi * a / Real.log s ≤ z.im - y ∧
      z.im - y ≤ 2 * Real.pi * b / Real.log s} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro z ⟨_, hz, hdiff, _⟩
    linarith [hz.2]
  apply hy
  simp only [hzero, Complex.zeroCountOn, finsum_mem_empty, mul_zero]

lemma lower_compare {s T a b d : ℝ} (hs : 1 < s) (hst : s ≤ T) (ha : 0 < a)
    (hd : d * Real.log T ≤ b * Real.log s) :
    zetaPairCorrelationCount s a d ≤ zetaPairCorrelationCount T a b := by
  have ht := hs.trans_le hst
  have hlo := div_le_div_of_nonneg_left (show 0 ≤ 2 * Real.pi * a by positivity)
    (Real.log_pos hs) (Real.log_le_log (by linarith : 0 < s) hst)
  have hhi : 2 * Real.pi * d / Real.log s ≤ 2 * Real.pi * b / Real.log T := by
    rw [div_le_div_iff₀ (Real.log_pos hs) (Real.log_pos ht), mul_assoc (2 * Real.pi) d,
      mul_assoc (2 * Real.pi) b]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [extend_count hs hst ha]
  unfold zetaPairCorrelationCount
  apply finsum_ordinate_le
  intro y _
  apply zeroCountOn_riemannZeta_mono
  · rintro z ⟨hr, hz, hl, hu⟩
    exact ⟨hr, Ioc_subset_Ioc_right hst hz, hlo.trans hl, hu.trans hhi⟩
  · exact (criticalStrip_isBounded T).subset fun _ h ↦ ⟨h.1, h.2.1⟩

lemma upper_compare {c s T a b d : ℝ} (hc : 0 < c*T) (hs : 1 < s)
    (hcs : c*T ≤ s) (hst : s ≤ T) (ha : 0 < a) (hb : 0 < b) (hb' : b ≤ 1)
    (hd : 0 < d) (hda : d * Real.log T ≤ a * Real.log s) :
    zetaPairCorrelationCount T a b ≤ zetaPairCorrelationCount s d b +
      ∑ᶠ y ∈ Ioc 0 T, zetaCriticalZeroMultiplicity y *
        Complex.zeroCountOn riemannZeta
          {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc (c*T) T ∧
            0 < z.im - y ∧ z.im - y ≤ 2 * Real.pi / Real.log T} := by
  have ht := hs.trans_le hst
  have hlog := Real.log_pos ht
  have hlo : 2 * Real.pi * d / Real.log s ≤ 2 * Real.pi * a / Real.log T := by
    rw [div_le_div_iff₀ (Real.log_pos hs) hlog, mul_assoc (2 * Real.pi) d,
      mul_assoc (2 * Real.pi) a]
    exact mul_le_mul_of_nonneg_left hda (by positivity)
  have hhi := div_le_div_of_nonneg_left (show 0 ≤ 2 * Real.pi * b by positivity)
    (Real.log_pos hs) (Real.log_le_log (by linarith : 0 < s) hst)
  have hunit : 2 * Real.pi * b / Real.log T ≤ 2 * Real.pi / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hb') hlog.le
  let A (y : ℝ) := {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc 0 s ∧
      2 * Real.pi * d / Real.log s ≤ z.im - y ∧ z.im - y ≤ 2 * Real.pi * b / Real.log s}
  let B (y : ℝ) := {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc (c*T) T ∧
      0 < z.im - y ∧ z.im - y ≤ 2 * Real.pi / Real.log T}
  rw [extend_count hs hst hd]
  unfold zetaPairCorrelationCount
  rw [← finsum_mem_add_distrib' (finite_mul_ordinate_support T
    (fun y ↦ Complex.zeroCountOn riemannZeta (A y))) (finite_mul_ordinate_support T
    (fun y ↦ Complex.zeroCountOn riemannZeta (B y)))]
  simp_rw [← mul_add]
  apply finsum_ordinate_le
  intro y _
  have hA : Bornology.IsBounded (A y) :=
    (criticalStrip_isBounded s).subset fun _ h ↦ ⟨h.1, h.2.1⟩
  have hB : Bornology.IsBounded (B y) := (criticalStrip_isBounded T).subset fun _ h ↦
    ⟨h.1, hc.trans h.2.1.1, h.2.1.2⟩
  rw [← zeroCountOn_riemannZeta_union_inter hA hB]
  refine le_trans (zeroCountOn_riemannZeta_mono ?_ (hA.union hB)) (Nat.le_add_right _ _)
  rintro z ⟨hr, hz, hl, hu⟩
  rcases le_or_gt z.im s with h|h
  · exact Or.inl ⟨hr, ⟨hz.1, h⟩, hlo.trans hl, hu.trans hhi⟩
  · exact Or.inr ⟨hr, ⟨hcs.trans_lt h, hz.2⟩,
      lt_of_lt_of_le (by positivity) hl, hu.trans hunit⟩

lemma log_margin {c a b : ℝ} (hc : 0 < c) (hab : a < b) :
    ∀ᶠ T : ℝ in atTop, a * Real.log T ≤ b * Real.log (c*T) := by
  have h := Real.tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hab)
  filter_upwards [h.eventually (eventually_ge_atTop (-b * Real.log c)),
    eventually_gt_atTop (0:ℝ)] with T hT hpos
  rw [Real.log_mul hc.ne' hpos.ne']
  linarith

lemma window_integrable {F : ℝ → ℝ} {s T : ℝ} (hs : 2 ≤ s) (hst : s ≤ T)
    (hi : ∀ t : ℝ, 2 ≤ t → IntervalIntegrable F volume 2 t) :
    IntervalIntegrable F volume s T := by
  apply (hi T (hs.trans hst)).mono_set
  rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
  exact Icc_subset_Icc_left hs

lemma height_window {F : ℝ → ℝ} {L c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (hi : ∀ t : ℝ, 2 ≤ t → IntervalIntegrable F volume 2 t)
    (h : Tendsto (fun T : ℝ ↦ (∫ s in (2:ℝ)..T, F s) / (T * (T / (2 * Real.pi) * Real.log T)))
      atTop (nhds (L / 2))) :
    Tendsto (fun T : ℝ ↦ (∫ s in c*T..T, F s) / ((T-c*T) * (T / (2 * Real.pi) * Real.log T)))
      atTop (nhds ((1+c)/2 * L)) := by
  have hscale : Tendsto (fun T : ℝ ↦ c*T) atTop atTop := tendsto_id.const_mul_atTop hc
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (c*T) / Real.log T) atTop (nhds 1) := by
    have hl := (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const 1
    rw [zero_add] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with T hT
    rw [Real.log_mul hc.ne' (by linarith : T ≠ 0), add_div, div_self (Real.log_pos hT).ne']
  have hlim := (h.sub (((h.comp hscale).mul hlog).mul_const (c^2))).div_const (1-c)
  rw [show (L / 2 - L / 2 * 1 * c^2) / (1-c) = (1+c)/2 * L from by
    apply (div_eq_iff (sub_pos.mpr hc').ne').2
    ring] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ), hscale.eventually (eventually_ge_atTop 2)]
    with T hT hcT
  have hcT' : c*T < T := mul_lt_of_lt_one_left (by linarith) hc'
  have hint := intervalIntegral.integral_add_adjacent_intervals
    (hi _ hcT) (window_integrable hcT hcT'.le hi)
  dsimp only [Function.comp_apply]
  rw [← hint]
  have ht : 0 < T := by linarith
  have hl := Real.log_pos hT
  have hlc := Real.log_pos (by linarith : 1 < c*T)
  have hct := sub_pos.mpr hcT'
  have h1 := sub_pos.mpr hc'
  field_simp
  ring

lemma mean_le {F : ℝ → ℝ} {s T A N : ℝ} (hst : s < T) (hn : 0 < N)
    (hi : IntervalIntegrable F volume s T) (h : ∀ t ∈ Icc s T, F t ≤ A) :
    (∫ t in s..T, F t) / ((T-s)*N) ≤ A / N := by
  have hw := sub_pos.mpr hst
  have he := intervalIntegral.integral_mono_on hst.le hi
    (intervalIntegrable_const (c := A)) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact (div_le_div_of_nonneg_right he (mul_pos hw hn).le).trans_eq
    (mul_div_mul_left A N hw.ne')

lemma le_mean {F : ℝ → ℝ} {s T A N : ℝ} (hst : s < T) (hn : 0 < N)
    (hi : IntervalIntegrable F volume s T) (h : ∀ t ∈ Icc s T, A ≤ F t) :
    A / N ≤ (∫ t in s..T, F t) / ((T-s)*N) := by
  have hw := sub_pos.mpr hst
  have he := intervalIntegral.integral_mono_on hst.le
    (intervalIntegrable_const (c := A)) hi h
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact (mul_div_mul_left A N hw.ne').symm.trans_le
    (div_le_div_of_nonneg_right he (mul_pos hw hn).le)

lemma lower_limit (hmean : H1) (hr : RiemannHypothesis) {a b : ℚ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {x : ℝ} (hx : x < ∫ u in (a:ℝ)..(b:ℝ), guePairKernel u) :
    ∀ᶠ T : ℝ in atTop, x < (zetaPairCorrelationCount T a b : ℝ) /
      (T / (2 * Real.pi) * Real.log T) := by
  let L := ∫ u in (a:ℝ)..(b:ℝ), guePairKernel u
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hab' : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  have hgap : 0 < (L-x)/2 := by unfold L; linarith
  obtain ⟨d, hd, hdb⟩ := exists_rat_btwn (show max (a:ℝ) ((b:ℝ)-(L-x)/2) < (b:ℝ)
    from max_lt hab' (sub_lt_self _ hgap))
  obtain ⟨had, hnear⟩ := max_lt_iff.mp hd
  obtain ⟨c, hc, hc'⟩ := exists_between (show max 0 (1-(L-x)/2) < (1:ℝ)
    from max_lt zero_lt_one (sub_lt_self _ hgap))
  obtain ⟨hpos, hclose⟩ := max_lt_iff.mp hc
  have hd1 : (d:ℝ) ≤ 1 := hdb.le.trans hb'
  have had' : a < d := by exact_mod_cast had
  have hd1' : d ≤ 1 := by exact_mod_cast hd1
  have hi := mean_integrable hmean hr ha had' hd1'
  have hm := hmean hr a d ha had' hd1'
  have hlim := height_window hpos hc' hi hm
  have hbound : x < (1+c)/2 * (∫ u in (a:ℝ)..(d:ℝ), guePairKernel u) := by
    have hadd : (∫ u in (a:ℝ)..(d:ℝ), guePairKernel u) +
        (∫ u in (d:ℝ)..(b:ℝ), guePairKernel u) = L :=
      intervalIntegral.integral_add_adjacent_intervals
        (guePairKernel_intervalIntegrable _ _) (guePairKernel_intervalIntegrable _ _)
    have hu : (∫ u in (a:ℝ)..(d:ℝ), guePairKernel u) ≤ 1 :=
      (gueIntegral_le_sub had.le).trans (by linarith)
    linarith [gueIntegral_le_sub hdb.le, mul_le_mul_of_nonneg_left hu (sub_pos.mpr hc').le]
  have hs : Tendsto (fun T : ℝ ↦ c*T) atTop atTop := tendsto_id.const_mul_atTop hpos
  filter_upwards [(tendsto_order.1 hlim).1 x hbound, log_margin hpos hdb,
    hs.eventually (eventually_ge_atTop 2), eventually_gt_atTop (1:ℝ)] with T hxT hlog hcT ht
  have ht0 : 0 < T := by linarith
  have hct : c*T < T := mul_lt_of_lt_one_left ht0 hc'
  have hl := Real.log_pos ht
  refine hxT.trans_le (mean_le hct (by positivity) (window_integrable hcT hct.le hi) ?_)
  intro s hst
  have hl' := Real.log_le_log (by linarith : 0 < c*T) hst.1
  exact Nat.cast_le.mpr (lower_compare (by linarith [hst.1]) hst.2 ha'
    (hlog.trans (mul_le_mul_of_nonneg_left hl' (ha'.trans hab').le)))

lemma upper_limit (hmean : H1) (htop : H2) (hr : RiemannHypothesis) {a b : ℚ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    {x : ℝ} (hx : (∫ u in (a:ℝ)..(b:ℝ), guePairKernel u) < x) :
    ∀ᶠ T : ℝ in atTop, (zetaPairCorrelationCount T a b : ℝ) /
      (T / (2 * Real.pi) * Real.log T) < x := by
  let L := ∫ u in (a:ℝ)..(b:ℝ), guePairKernel u
  let ε := (x-L)/3
  have he : 0 < ε := by unfold ε L; linarith
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hab' : (a:ℝ) < (b:ℝ) := by exact_mod_cast hab
  have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast hb
  obtain ⟨d, hd, hda⟩ := exists_rat_btwn (show max 0 ((a:ℝ)-ε) < (a:ℝ)
    from max_lt ha' (sub_lt_self _ he))
  obtain ⟨hd', hnear⟩ := max_lt_iff.mp hd
  obtain ⟨c, hc, hc', htail⟩ := htop hr ε he
  have hd0 : 0 < d := by exact_mod_cast hd'
  have hdb : d < b := by exact_mod_cast hda.trans hab'
  have hi := mean_integrable hmean hr hd0 hdb hb
  have hm := hmean hr d b hd0 hdb hb
  have hlim := height_window hc hc' hi hm
  have hbound : (1+c)/2 * (∫ u in (d:ℝ)..(b:ℝ), guePairKernel u) < x - ε := by
    have hadd : (∫ u in (d:ℝ)..(a:ℝ), guePairKernel u) + L =
        (∫ u in (d:ℝ)..(b:ℝ), guePairKernel u) :=
      intervalIntegral.integral_add_adjacent_intervals
        (guePairKernel_intervalIntegrable _ _) (guePairKernel_intervalIntegrable _ _)
    apply lt_of_le_of_lt (mul_le_of_le_one_left
      (gueIntegral_nonneg (hda.trans hab').le) (by linarith : (1+c)/2 ≤ 1))
    linarith [gueIntegral_le_sub hda.le, show 3 * ε = x - L by unfold ε; ring]
  have hs : Tendsto (fun T : ℝ ↦ c*T) atTop atTop := tendsto_id.const_mul_atTop hc
  filter_upwards [(tendsto_order.1 hlim).2 (x-ε) hbound, log_margin hc hda, htail,
    hs.eventually (eventually_ge_atTop 2), eventually_gt_atTop (1:ℝ)] with T hxT hlog hE hcT ht
  have ht0 : 0 < T := by linarith
  have hct : c*T < T := mul_lt_of_lt_one_left ht0 hc'
  have hl := Real.log_pos ht
  let E : ℕ := ∑ᶠ y ∈ Ioc 0 T, zetaCriticalZeroMultiplicity y *
    Complex.zeroCountOn riemannZeta
      {z : ℂ | z.re = 1 / 2 ∧ z.im ∈ Ioc (c*T) T ∧
        0 < z.im - y ∧ z.im - y ≤ 2 * Real.pi / Real.log T}
  have heT : (E:ℝ) / (T / (2 * Real.pi) * Real.log T) < ε := hE
  have hh : ((zetaPairCorrelationCount T a b : ℝ) - E) /
      (T / (2 * Real.pi) * Real.log T) < x-ε := by
    refine lt_of_le_of_lt (le_mean hct (by positivity) (window_integrable hcT hct.le hi) ?_) hxT
    intro s hst
    have hl' := Real.log_le_log (by linarith : 0 < c*T) hst.1
    apply sub_le_iff_le_add.mpr
    have hcomp : zetaPairCorrelationCount T a b ≤ zetaPairCorrelationCount s d b + E :=
      upper_compare (by linarith) (by linarith [hst.1]) hst.1 hst.2 ha' (ha'.trans hab') hb'
        hd' (hlog.trans (mul_le_mul_of_nonneg_left hl' ha'.le))
    exact_mod_cast hcomp
  rw [sub_div] at hh
  linarith only [hh, heT]

theorem main : H1 → H2 → OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H1 := by
  intro hmean htop hr a b ha hab hb
  exact tendsto_order.2 ⟨fun _ hx ↦ lower_limit hmean hr ha hab hb hx,
    fun _ hx ↦ upper_limit hmean htop hr ha hab hb hx⟩

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H1_R3
