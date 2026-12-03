import OMAReductions.R_oeis_a361826_R1
import Mathlib

/-! H3 of oeis-a361826.R1: on [0, pi/2] the function n cos x - sqrt x is continuous and strictly
decreasing, nonnegative at 0 and nonpositive at pi/2, so it has exactly one zero there. -/
namespace A361826H3
open Real

theorem h3 : OMA.R_oeis_a361826_R1.H3 := by
  intro n hn
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set f : ℝ → ℝ := fun x => (n : ℝ) * Real.cos x - Real.sqrt x with hf
  have hcont : ContinuousOn f (Set.Icc 0 (π / 2)) := by
    apply Continuous.continuousOn
    exact (continuous_const.mul Real.continuous_cos).sub Real.continuous_sqrt
  have hanti : StrictAntiOn f (Set.Icc 0 (π / 2)) := by
    intro a ha b hb hab
    have hc : Real.cos b < Real.cos a :=
      Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
    have hs : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab.le
    simp only [hf]
    nlinarith
  have hf0 : 0 ≤ f 0 := by simp [hf]
  have hfp : f (π / 2) ≤ 0 := by
    simp only [hf, Real.cos_pi_div_two, mul_zero, zero_sub, neg_nonpos]
    exact Real.sqrt_nonneg _
  obtain ⟨x0, hx0, hfx0⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hfp, hf0⟩
  have hset : ({x : ℝ | 0 ≤ x ∧ (n : ℝ) * Real.cos x = Real.sqrt x} ∩ Set.Icc 0 (π / 2)) = {x0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, he⟩, hx⟩
      have hfx : f x = 0 := by simp only [hf]; linarith
      exact hanti.injOn hx hx0 (hfx.trans hfx0.symm)
    · rintro rfl
      refine ⟨⟨hx0.1, ?_⟩, hx0⟩
      have : f x = 0 := hfx0
      simp only [hf] at this
      linarith
  rw [hset, Set.ncard_singleton]

end A361826H3

theorem OMA.solution : OMA.R_oeis_a361826_R1.H3 := A361826H3.h3
