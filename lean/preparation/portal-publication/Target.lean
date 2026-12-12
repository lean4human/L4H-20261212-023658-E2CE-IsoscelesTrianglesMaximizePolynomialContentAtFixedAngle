import Mathlib

def wishpool_target_prop : Prop :=
  let triangle : ℂ → ℂ → ℂ → Set ℂ := fun a b c =>
    interior (convexHull ℝ ({a, b, c} : Set ℂ))
  let admissible : ℝ → ℂ → ℂ → ℂ → Prop := fun θ a b c =>
    a ≠ b ∧ a ≠ c ∧
      MeasureTheory.volume (triangle a b c) = 1 ∧
      ((b - a).re * (c - a).re + (b - a).im * (c - a).im =
        ‖b - a‖ * ‖c - a‖ * Real.cos θ)
  let rho : ℕ → Set ℂ → ℝ := fun N Ω =>
    ⨅ p : Polynomial.degreeLE ℂ (N : WithBot ℕ),
      MeasureTheory.integral (MeasureTheory.volume.restrict Ω)
        (fun z : ℂ => ‖(starRingEnd ℂ) z - (p : Polynomial ℂ).eval z‖ ^ 2)
  ∀ (N : ℕ) (θ : ℝ), 0 < N → 0 < θ → θ < Real.pi →
    ∃ a b c : ℂ, admissible θ a b c ∧ ‖b - a‖ = ‖c - a‖ ∧
      ∀ x y z : ℂ, admissible θ x y z →
        rho N (triangle x y z) ≤ rho N (triangle a b c)
