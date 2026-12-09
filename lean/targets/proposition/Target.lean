import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set

/-- Triangle locality in Eq. (1). The input to the integral is
`t = (α, (β, γ))`, with independent uniform sources on `[0, 1]`. -/
def isTriangleLocal (p : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∃ pA pB pC : Fin 4 → ℝ → ℝ → ℝ,
    (∀ a, Measurable (Function.uncurry (pA a))) ∧
    (∀ b, Measurable (Function.uncurry (pB b))) ∧
    (∀ c, Measurable (Function.uncurry (pC c))) ∧
    (∀ a x y, 0 ≤ pA a x y) ∧ (∀ b x y, 0 ≤ pB b x y) ∧ (∀ c x y, 0 ≤ pC c x y) ∧
    (∀ x y, ∑ a, pA a x y = 1) ∧ (∀ x y, ∑ b, pB b x y = 1) ∧
    (∀ x y, ∑ c, pC c x y = 1) ∧
    ∀ a b c, p a b c = ∫ t in Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      pA a t.2.1 t.2.2 * pB b t.2.2 t.1 * pC c t.1 t.2.1

/-- Codes for the outcome types `111`, `112` and `123`. -/
def outcomeType (a b c : Fin 4) : ℕ := ({a, b, c} : Finset (Fin 4)).card

/-- The set of ordered outcome triples of type `m`. -/
def outcomeTriples (m : ℕ) : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t => outcomeType t.1 t.2.1 t.2.2 = m

/-- The mean probability within one outcome type. -/
noncomputable def typeMean (p : Fin 4 → Fin 4 → Fin 4 → ℝ) (m : ℕ) : ℝ :=
  (∑ t ∈ outcomeTriples m, p t.1 t.2.1 t.2.2) / (outcomeTriples m).card

/-- The squared deviation from the corresponding type mean, summed over all triples. -/
noncomputable def deltaL2 (p : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, (typeMean p (outcomeType a b c) - p a b c) ^ 2

/-- The probability that all three parties have equal outcomes. -/
def s111 (p : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ k, p k k k

/-- Bäumer et al., arXiv:2405.08939v1, Eq. (10) with the printed decimals
`5.211` and `0.316` interpreted exactly. -/
def wishpool_target_prop : Prop :=
  ∀ p, isTriangleLocal p → s111 p - 5211 / 1000 * deltaL2 p ≤ 316 / 1000
