import Mathlib
import Target

open MeasureTheory Set

private noncomputable def binA (x : ℝ) : Fin 5 :=
  if x < 1 / 10 then 0
  else if x < 3 / 20 then 1
  else if x < 11 / 20 then 2
  else if x < 7 / 10 then 3
  else 4

private noncomputable def binB (x : ℝ) : Fin 2 :=
  if x < 1 / 2 then 0 else 1

private noncomputable def binC (x : ℝ) : Fin 4 :=
  if x < 3 / 20 then 0
  else if x < 1 / 4 then 1
  else if x < 13 / 20 then 2
  else 3

private def waZ : Fin 5 → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => 8
  | 3 => 3
  | 4 => 6

private def wbZ : Fin 2 → ℤ
  | 0 => 1
  | 1 => 1

private def wcZ : Fin 4 → ℤ
  | 0 => 3
  | 1 => 2
  | 2 => 8
  | 3 => 7

private def tblAZ : Fin 4 → Fin 2 → Fin 4 → ℤ
  | 0, 1, 1 => 2
  | 1, 1, 1 => 1
  | 3, 0, 0 => 3
  | 2, 0, 1 => 3
  | 1, 0, 2 => 3
  | 2, 0, 3 => 3
  | 3, 1, 0 => 3
  | 0, 1, 2 => 3
  | 3, 1, 3 => 3
  | _, _, _ => 0

private def tblBZ : Fin 4 → Fin 4 → Fin 5 → ℤ
  | 0, 0, 0 => 3
  | 3, 0, 1 => 3
  | 3, 0, 2 => 3
  | 3, 0, 3 => 3
  | 0, 0, 4 => 1
  | 1, 0, 4 => 2
  | 2, 1, 0 => 3
  | 2, 1, 1 => 3
  | 2, 1, 2 => 3
  | 0, 1, 3 => 3
  | 2, 1, 4 => 3
  | 2, 2, 0 => 1
  | 3, 2, 0 => 2
  | 2, 2, 1 => 1
  | 3, 2, 1 => 2
  | 1, 2, 2 => 3
  | 0, 2, 3 => 3
  | 0, 2, 4 => 3
  | 2, 3, 0 => 3
  | 2, 3, 1 => 3
  | 3, 3, 2 => 3
  | 0, 3, 3 => 1
  | 1, 3, 3 => 2
  | 2, 3, 4 => 3
  | _, _, _ => 0

private def tblCZ : Fin 4 → Fin 5 → Fin 2 → ℤ
  | 2, 0, 0 => 3
  | 1, 0, 1 => 3
  | 2, 1, 0 => 3
  | 3, 1, 1 => 3
  | 1, 2, 0 => 3
  | 3, 2, 1 => 3
  | 3, 3, 0 => 3
  | 0, 3, 1 => 3
  | 2, 4, 0 => 3
  | 0, 4, 1 => 3
  | _, _, _ => 0

private def pZ (a b c : Fin 4) : ℤ :=
  ∑ i : Fin 5, waZ i * ∑ j : Fin 2, wbZ j * ∑ k : Fin 4, wcZ k *
    (tblAZ a j k * tblBZ b k i * tblCZ c i j)

private def s111Z : ℤ := ∑ k : Fin 4, pZ k k k

private def sumTypeZ (m : ℕ) : ℤ :=
  ∑ t ∈ outcomeTriples m, pZ t.1 t.2.1 t.2.2

private def typeScale : ℕ → ℤ
  | 1 => 18
  | 2 => 2
  | 3 => 3
  | _ => 0

private def meanScaledZ (m : ℕ) : ℤ :=
  typeScale m * sumTypeZ m

private def deltaL2Z : ℤ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
    (meanScaledZ (outcomeType a b c) - 72 * pZ a b c) ^ 2

private lemma tblAZ_nonneg : ∀ a j k, (0 : ℤ) ≤ tblAZ a j k := by decide
private lemma tblBZ_nonneg : ∀ b k i, (0 : ℤ) ≤ tblBZ b k i := by decide
private lemma tblCZ_nonneg : ∀ c i j, (0 : ℤ) ≤ tblCZ c i j := by decide

private lemma tblAZ_sum : ∀ j k, ∑ a : Fin 4, tblAZ a j k = 3 := by decide
private lemma tblBZ_sum : ∀ k i, ∑ b : Fin 4, tblBZ b k i = 3 := by decide
private lemma tblCZ_sum : ∀ i j, ∑ c : Fin 4, tblCZ c i j = 3 := by decide

private lemma outcomeType_mem : ∀ a b c : Fin 4,
    outcomeType a b c = 1 ∨ outcomeType a b c = 2 ∨ outcomeType a b c = 3 := by decide

private lemma outcomeTriples_card_1 : (outcomeTriples 1).card = 4 := by decide
private lemma outcomeTriples_card_2 : (outcomeTriples 2).card = 36 := by decide
private lemma outcomeTriples_card_3 : (outcomeTriples 3).card = 24 := by decide

private lemma counterexample_ineq_Z :
    316 * (72 * 21600 : ℤ) ^ 2 <
      1000 * s111Z * 72 * (72 * 21600) - 5211 * deltaL2Z := by
  decide

private lemma measurable_binA : Measurable binA := by
  unfold binA
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma measurable_binB : Measurable binB := by
  unfold binB
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma measurable_binC : Measurable binC := by
  unfold binC
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

private lemma setIntegral_Ioc_const_of_eq {a b c : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Ioo a b, f x = c) :
    ∫ x in Ioc a b, f x = (b - a) * c := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  rw [setIntegral_congr_fun measurableSet_Ioo hf]
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_Ioc_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (h1 : IntegrableOn f (Ioc a b)) (h2 : IntegrableOn f (Ioc b c)) :
    ∫ x in Ioc a c, f x = (∫ x in Ioc a b, f x) + (∫ x in Ioc b c, f x) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2

private lemma integrableOn_of_fin {n : ℕ} {a b : ℝ} (g : Fin n → ℝ) {bin : ℝ → Fin n}
    (hbin : Measurable bin) : IntegrableOn (fun x => g (bin x)) (Ioc a b) := by
  have hm : Measurable (fun x => g (bin x)) := (Measurable.of_discrete).comp hbin
  have hbd : ∃ C, ∀ x, ‖g (bin x)‖ ≤ C := by
    refine ⟨∑ i : Fin n, ‖g i‖, fun x => ?_⟩
    exact Finset.single_le_sum (fun i _ => norm_nonneg (g i)) (Finset.mem_univ (bin x))
  rcases hbd with ⟨C, hC⟩
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => hC x)

private lemma integral_binA (h : Fin 5 → ℝ) :
    ∫ x in Icc (0 : ℝ) 1, h (binA x) = ∑ i : Fin 5, ((waZ i : ℝ) / 20) * h i := by
  rw [integral_Icc_eq_integral_Ioc]
  have hint : ∀ a b : ℝ, IntegrableOn (fun x => h (binA x)) (Ioc a b) :=
    fun _ _ => integrableOn_of_fin h measurable_binA
  rw [integral_Ioc_split (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [integral_Ioc_split (by norm_num : (1 / 10 : ℝ) ≤ 3 / 20) (by norm_num : (3 / 20 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [integral_Ioc_split (by norm_num : (3 / 20 : ℝ) ≤ 11 / 20) (by norm_num : (11 / 20 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [integral_Ioc_split (by norm_num : (11 / 20 : ℝ) ≤ 7 / 10) (by norm_num : (7 / 10 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 0) (fun x hx => by
    have : binA x = 0 := by unfold binA; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 1) (fun x hx => by
    have : binA x = 1 := by unfold binA; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 2) (fun x hx => by
    have : binA x = 2 := by unfold binA; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 3) (fun x hx => by
    have : binA x = 3 := by unfold binA; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 4) (fun x hx => by
    have : binA x = 4 := by unfold binA; split_ifs <;> first | rfl | linarith [hx.1, hx.2]
    rw [this])]
  simp only [Fin.sum_univ_five, waZ, Int.cast_ofNat]
  ring

private lemma integral_binB (h : Fin 2 → ℝ) :
    ∫ y in Icc (0 : ℝ) 1, h (binB y) = ∑ j : Fin 2, ((wbZ j : ℝ) / 2) * h j := by
  rw [integral_Icc_eq_integral_Ioc]
  have hint : ∀ a b : ℝ, IntegrableOn (fun y => h (binB y)) (Ioc a b) :=
    fun _ _ => integrableOn_of_fin h measurable_binB
  rw [integral_Ioc_split (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 0) (fun y hy => by
    have : binB y = 0 := by unfold binB; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 1) (fun y hy => by
    have : binB y = 1 := by unfold binB; split_ifs <;> first | rfl | linarith [hy.1, hy.2]
    rw [this])]
  simp only [Fin.sum_univ_two, wbZ, Int.cast_one]
  ring

private lemma integral_binC (h : Fin 4 → ℝ) :
    ∫ z in Icc (0 : ℝ) 1, h (binC z) = ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * h k := by
  rw [integral_Icc_eq_integral_Ioc]
  have hint : ∀ a b : ℝ, IntegrableOn (fun z => h (binC z)) (Ioc a b) :=
    fun _ _ => integrableOn_of_fin h measurable_binC
  rw [integral_Ioc_split (by norm_num : (0 : ℝ) ≤ 3 / 20) (by norm_num : (3 / 20 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [integral_Ioc_split (by norm_num : (3 / 20 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [integral_Ioc_split (by norm_num : (1 / 4 : ℝ) ≤ 13 / 20) (by norm_num : (13 / 20 : ℝ) ≤ 1)
    (hint _ _) (hint _ _)]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 0) (fun z hz => by
    have : binC z = 0 := by unfold binC; split_ifs <;> first | rfl | linarith [hz.1, hz.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 1) (fun z hz => by
    have : binC z = 1 := by unfold binC; split_ifs <;> first | rfl | linarith [hz.1, hz.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 2) (fun z hz => by
    have : binC z = 2 := by unfold binC; split_ifs <;> first | rfl | linarith [hz.1, hz.2]
    rw [this])]
  rw [setIntegral_Ioc_const_of_eq (by norm_num) (c := h 3) (fun z hz => by
    have : binC z = 3 := by unfold binC; split_ifs <;> first | rfl | linarith [hz.1, hz.2]
    rw [this])]
  simp only [Fin.sum_univ_four, wcZ, Int.cast_ofNat]
  ring

private lemma triple_integral_bins (g : Fin 5 → Fin 2 → Fin 4 → ℝ) :
    (∫ t in Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
      g (binA t.1) (binB t.2.1) (binC t.2.2)) =
    ∑ i : Fin 5, ((waZ i : ℝ) / 20) *
      ∑ j : Fin 2, ((wbZ j : ℝ) / 2) *
        ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * g i j k := by
  have hm3 : Measurable (fun t : ℝ × ℝ × ℝ => g (binA t.1) (binB t.2.1) (binC t.2.2)) := by
    have h1 : Measurable (fun t : ℝ × ℝ × ℝ => (binA t.1, (binB t.2.1, binC t.2.2))) :=
      (measurable_binA.comp measurable_fst).prodMk
        ((measurable_binB.comp (measurable_fst.comp measurable_snd)).prodMk
          (measurable_binC.comp (measurable_snd.comp measurable_snd)))
    exact (Measurable.of_discrete (f := fun q : Fin 5 × Fin 2 × Fin 4 => g q.1 q.2.1 q.2.2)).comp h1
  have hbd : ∃ C, ∀ i j k, ‖g i j k‖ ≤ C := by
    refine ⟨∑ i : Fin 5, ∑ j : Fin 2, ∑ k : Fin 4, ‖g i j k‖, fun i j k => ?_⟩
    calc ‖g i j k‖ ≤ ∑ k' : Fin 4, ‖g i j k'‖ :=
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ j' : Fin 2, ∑ k' : Fin 4, ‖g i j' k'‖ :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin 5, ∑ j' : Fin 2, ∑ k' : Fin 4, ‖g i' j' k'‖ :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)
  rcases hbd with ⟨C, hC⟩
  have hfin : volume (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hint3 : IntegrableOn (fun t : ℝ × ℝ × ℝ => g (binA t.1) (binB t.2.1) (binC t.2.2))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrableOn_const (hs := hfin.ne) (C := C)).mono' hm3.aestronglyMeasurable
      (ae_of_all _ fun t => hC _ _ _)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint3]
  have hinner : ∀ x : ℝ,
      (∫ u in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g (binA x) (binB u.1) (binC u.2)) =
      ∑ j : Fin 2, ((wbZ j : ℝ) / 2) * ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * g (binA x) j k := by
    intro x
    have hm2 : Measurable (fun u : ℝ × ℝ => g (binA x) (binB u.1) (binC u.2)) := by
      have h2 : Measurable (fun u : ℝ × ℝ => (binB u.1, binC u.2)) :=
        (measurable_binB.comp measurable_fst).prodMk (measurable_binC.comp measurable_snd)
      exact (Measurable.of_discrete (f := fun q : Fin 2 × Fin 4 => g (binA x) q.1 q.2)).comp h2
    have hfin2 : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      simp
    have hint2 : IntegrableOn (fun u : ℝ × ℝ => g (binA x) (binB u.1) (binC u.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrableOn_const (hs := hfin2.ne) (C := C)).mono' hm2.aestronglyMeasurable
        (ae_of_all _ fun u => hC _ _ _)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint2]
    have hc : ∀ y : ℝ, (∫ z in Icc (0 : ℝ) 1, g (binA x) (binB y) (binC z)) =
        ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * g (binA x) (binB y) k :=
      fun y => integral_binC (fun k => g (binA x) (binB y) k)
    simp_rw [hc]
    exact integral_binB (fun j => ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * g (binA x) j k)
  simp_rw [hinner]
  exact integral_binA (fun i => ∑ j : Fin 2, ((wbZ j : ℝ) / 2) * ∑ k : Fin 4, ((wcZ k : ℝ) / 20) * g i j k)

private noncomputable def pR (a b c : Fin 4) : ℝ := (pZ a b c : ℝ) / 21600

private lemma measurable_uncurry_bins {m n : ℕ} (f : Fin m → Fin n → ℝ)
    {b1 : ℝ → Fin m} {b2 : ℝ → Fin n} (hb1 : Measurable b1) (hb2 : Measurable b2) :
    Measurable (Function.uncurry fun x y => f (b1 x) (b2 y)) := by
  change Measurable ((fun q : Fin m × Fin n => f q.1 q.2) ∘ (fun u : ℝ × ℝ => (b1 u.1, b2 u.2)))
  exact Measurable.of_discrete.comp ((hb1.comp measurable_fst).prodMk (hb2.comp measurable_snd))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  have hloc : isTriangleLocal pR := by
    refine ⟨fun a y z => (tblAZ a (binB y) (binC z) : ℝ) / 3,
            fun b z x => (tblBZ b (binC z) (binA x) : ℝ) / 3,
            fun c x y => (tblCZ c (binA x) (binB y) : ℝ) / 3,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      exact measurable_uncurry_bins (fun j k => (tblAZ a j k : ℝ) / 3) measurable_binB measurable_binC
    · intro b
      exact measurable_uncurry_bins (fun k i => (tblBZ b k i : ℝ) / 3) measurable_binC measurable_binA
    · intro c
      exact measurable_uncurry_bins (fun i j => (tblCZ c i j : ℝ) / 3) measurable_binA measurable_binB
    · intro a y z
      exact div_nonneg (by simpa using (Int.cast_le (R := ℝ)).mpr (tblAZ_nonneg a (binB y) (binC z))) (by norm_num)
    · intro b z x
      exact div_nonneg (by simpa using (Int.cast_le (R := ℝ)).mpr (tblBZ_nonneg b (binC z) (binA x))) (by norm_num)
    · intro c x y
      exact div_nonneg (by simpa using (Int.cast_le (R := ℝ)).mpr (tblCZ_nonneg c (binA x) (binB y))) (by norm_num)
    · intro y z
      have h : ((∑ a : Fin 4, tblAZ a (binB y) (binC z) : ℤ) : ℝ) = (3 : ℝ) := by
        rw [tblAZ_sum]; norm_num
      rw [Int.cast_sum] at h
      rw [← Finset.sum_div, h]
      norm_num
    · intro z x
      have h : ((∑ b : Fin 4, tblBZ b (binC z) (binA x) : ℤ) : ℝ) = (3 : ℝ) := by
        rw [tblBZ_sum]; norm_num
      rw [Int.cast_sum] at h
      rw [← Finset.sum_div, h]
      norm_num
    · intro x y
      have h : ((∑ c : Fin 4, tblCZ c (binA x) (binB y) : ℤ) : ℝ) = (3 : ℝ) := by
        rw [tblCZ_sum]; norm_num
      rw [Int.cast_sum] at h
      rw [← Finset.sum_div, h]
      norm_num
    · intro a b c
      have h := triple_integral_bins (fun i j k =>
        ((tblAZ a j k : ℝ) / 3) * ((tblBZ b k i : ℝ) / 3) * ((tblCZ c i j : ℝ) / 3))
      rw [h]
      simp only [pR, pZ, Int.cast_sum, Int.cast_mul]
      simp only [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  have hle := htarget pR hloc
  have hs111 : s111 pR = (s111Z : ℝ) / 21600 := by
    simp only [s111, s111Z, pR, Int.cast_sum, Finset.sum_div]
  have hmean : ∀ a b c : Fin 4,
      typeMean pR (outcomeType a b c) = (meanScaledZ (outcomeType a b c) : ℝ) / (72 * 21600) := by
    intro a b c
    have hm := outcomeType_mem a b c
    rcases hm with hm1 | hm2 | hm3
    · rw [hm1]
      simp only [typeMean, meanScaledZ, typeScale, sumTypeZ, pR, outcomeTriples_card_1,
        Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Nat.cast_ofNat]
      rw [← Finset.sum_div]
      ring
    · rw [hm2]
      simp only [typeMean, meanScaledZ, typeScale, sumTypeZ, pR, outcomeTriples_card_2,
        Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Nat.cast_ofNat]
      rw [← Finset.sum_div]
      ring
    · rw [hm3]
      simp only [typeMean, meanScaledZ, typeScale, sumTypeZ, pR, outcomeTriples_card_3,
        Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Nat.cast_ofNat]
      rw [← Finset.sum_div]
      ring
  have hd2 : deltaL2 pR = (deltaL2Z : ℝ) / (72 * 21600) ^ 2 := by
    simp only [deltaL2, deltaL2Z, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hmean a b c]
    simp only [pR]
    ring
  have hineqR : ((316 * (72 * 21600 : ℤ) ^ 2 : ℤ) : ℝ) <
      ((1000 * s111Z * 72 * (72 * 21600) - 5211 * deltaL2Z : ℤ) : ℝ) :=
    Int.cast_lt.mpr counterexample_ineq_Z
  push_cast at hineqR
  rw [hs111, hd2] at hle
  have hpos : (0 : ℝ) < 1000 * (72 * 21600 : ℝ) ^ 2 := by norm_num
  have hmul : (s111Z / 21600 - 5211 / 1000 * (deltaL2Z / (72 * 21600) ^ 2)) *
      (1000 * (72 * 21600 : ℝ) ^ 2) ≤ (316 / 1000 : ℝ) * (1000 * (72 * 21600 : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_right hle hpos.le
  linarith
