import Target

open Finset PowerSeries

-- ========== Part 1 ==========


/-- Finite product `∏_{m=1}^{N} (1 - X^(k*m))` in `ℤ⟦X⟧`. -/
noncomputable def fkTrunc (k N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k * m))

/-- Power series `f_k = ∏_{m ≥ 1} (1 - X^(k*m))` defined by coefficient stabilization. -/
noncomputable def fk (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => (fkTrunc k d).coeff d

lemma coeff_mul_one_sub_X_pow (p : PowerSeries ℤ) {r d : ℕ} (hr : d < r) :
    (p * (1 - PowerSeries.X ^ r)).coeff d = p.coeff d := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hr]

lemma fkTrunc_coeff_eq {k d N : ℕ} (hk : 1 ≤ k) (hN : d ≤ N) :
    (fkTrunc k N).coeff d = (fkTrunc k d).coeff d := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    unfold fkTrunc
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm]
    have hlt : d < k * (m + 1) := by
      calc d ≤ m := hm
        _ < m + 1 := Nat.lt_succ_self m
        _ = 1 * (m + 1) := (one_mul _).symm
        _ ≤ k * (m + 1) := Nat.mul_le_mul_right _ hk
    rw [coeff_mul_one_sub_X_pow _ hlt]
    exact ih

lemma fk_coeff_eq_trunc {k d N : ℕ} (hk : 1 ≤ k) (hN : d ≤ N) :
    (fk k).coeff d = (fkTrunc k N).coeff d := by
  unfold fk
  rw [PowerSeries.coeff_mk]
  exact (fkTrunc_coeff_eq hk hN).symm

lemma fk_coeff_zero (k : ℕ) : (fk k).coeff 0 = 1 := by
  unfold fk fkTrunc
  simp

lemma coeff_mul_eq_of_eq_le {d : ℕ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (hp : ∀ i ≤ d, p₁.coeff i = p₂.coeff i) (hq : ∀ i ≤ d, q₁.coeff i = q₂.coeff i) :
    (p₁ * q₁).coeff d = (p₂ * q₂).coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [hp xy.1 (by omega), hq xy.2 (by omega)]

/-- `MarkedPartition m` is finite. -/
instance instFiniteMarkedPartition (m : ℕ) : Finite (YaqubiMirzavaziri63.MarkedPartition m) := by
  unfold YaqubiMirzavaziri63.MarkedPartition
  infer_instance

/-- `MarkedPartition m` cardinality equals the partition generating function coefficient. -/
lemma card_markedPartition (m : ℕ) :
    (Nat.card (YaqubiMirzavaziri63.MarkedPartition m) : ℤ) =
      (Nat.Partition.genFun (fun _ c => (c : ℤ))).coeff m := by
  rw [Nat.Partition.coeff_genFun]
  unfold YaqubiMirzavaziri63.MarkedPartition
  rw [Nat.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  push_cast
  rw [← Finset.prod_coe_sort (s := p.parts.toFinset)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Multiset.toFinsupp_apply]

/-- Generating function of `MarkedPartition` as a `PowerSeries ℤ`. -/
noncomputable def A1ps : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card (YaqubiMirzavaziri63.MarkedPartition m) : ℤ)

/-- Generating function of `MarkedTuple k` as a `PowerSeries ℤ`. -/
noncomputable def Akps (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card (YaqubiMirzavaziri63.MarkedTuple k m) : ℤ)

lemma A1ps_eq_genFun : A1ps = Nat.Partition.genFun (fun _ c => (c : ℤ)) := by
  ext m
  rw [A1ps, PowerSeries.coeff_mk, card_markedPartition]

/-- `Akps k = A1ps ^ k`. -/
lemma Akps_eq_pow (k : ℕ) : Akps k = A1ps ^ k := by
  ext m
  rw [Akps, PowerSeries.coeff_mk]
  unfold YaqubiMirzavaziri63.MarkedTuple
  rw [Nat.card_sigma]
  rw [PowerSeries.coeff_pow]
  push_cast
  rw [← Finset.sum_coe_sort ((Finset.range k).finsuppAntidiag m)]
  refine Finset.sum_congr rfl fun sizes _ => ?_
  rw [Nat.card_pi]
  push_cast
  rw [← Finset.prod_coe_sort (s := Finset.range k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [A1ps, PowerSeries.coeff_mk]

/-- Finite polynomial identity:
    `(1 - t)^2 * (1 + ∑_{j=1}^d j * t^j) = 1 - t + t^2 - (d+1) t^(d+1) + d t^(d+2)`. -/
lemma factor_mul_geom_deriv (t : PowerSeries ℤ) (d : ℕ) :
    (1 - t) ^ 2 * (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
      1 - t + t ^ 2 - ((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) + (d : PowerSeries ℤ) * t ^ (d + 2) := by
  induction d with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero, mul_one,
      Nat.zero_add, Nat.cast_one, one_mul, pow_one, Nat.cast_zero, zero_mul]
    ring
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [show (1 : PowerSeries ℤ) + (((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) +
        ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
      (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) +
        ((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) by ring]
    rw [mul_add, ih]
    push_cast
    ring

/-- Therefore `(1 - t)(1 - t^2)(1 - t^3) * (1 + ∑_{j=1}^d j * t^j) = (1 - t^6) + t^(d+1) * R`. -/
lemma factor_triple_mul_geom_deriv (t : PowerSeries ℤ) (d : ℕ) :
    ∃ R : PowerSeries ℤ,
      (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
        (1 - t ^ 6) + t ^ (d + 1) * R := by
  have hfac : (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) = (1 + t) * (1 - t ^ 3) * (1 - t) ^ 2 := by ring
  rw [hfac, mul_assoc, factor_mul_geom_deriv]
  refine ⟨(1 + t) * (1 - t ^ 3) * (-((d + 1 : ℕ) : PowerSeries ℤ) + (d : PowerSeries ℤ) * t), ?_⟩
  ring

/-- Coefficient of `1 + ∑_{j=1}^d j * X^(i*j)` at `c`. -/
lemma coeff_one_add_geom (i d c : ℕ) (hi : 1 ≤ i) (hc : c ≤ d) :
    (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)).coeff c =
      if c = 0 then 1 else if i ∣ c then ((c / i : ℕ) : ℤ) else 0 := by
  rw [map_add, map_sum, PowerSeries.coeff_one]
  have hterm : ∀ j ∈ Finset.Icc 1 d,
      ((j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)).coeff c =
        if c = i * j then (j : ℤ) else 0 := by
    intro j _
    rw [show (j : PowerSeries ℤ) = PowerSeries.C (j : ℤ) from (map_natCast PowerSeries.C j).symm]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : ∀ j ∈ Finset.Icc 1 d, (if (0 : ℕ) = i * j then (j : ℤ) else 0) = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hne : (0 : ℕ) ≠ i * j := by nlinarith
      simp [hne]
    rw [Finset.sum_eq_zero h0]
    simp
  · simp only [hc0, ↓reduceIte, zero_add]
    by_cases hdvd : i ∣ c
    · simp only [hdvd, ↓reduceIte]
      have hq_mem : c / i ∈ Finset.Icc 1 d := by
        rw [Finset.mem_Icc]
        refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd) (by omega),
          le_trans (Nat.div_le_self c i) hc⟩
      rw [Finset.sum_eq_single (c / i)]
      · simp [Nat.mul_div_cancel' hdvd]
      · intro j _ hne
        have : c ≠ i * j := by
          intro h
          apply hne
          rw [h, Nat.mul_div_cancel_left j (by omega)]
        simp [this]
      · intro h; exact absurd hq_mem h
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : c ≠ i * j := fun h => hdvd ⟨j, h⟩
      simp [this]

/-- Finite product truncation for `A1ps`. -/
lemma A1ps_coeff_eq_finite_prod {d k : ℕ} (hk : k ≤ d) :
    A1ps.coeff k =
      (∏ i ∈ Finset.Icc 1 d,
        (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))).coeff k := by
  rw [A1ps_eq_genFun, Nat.Partition.coeff_genFun, PowerSeries.coeff_prod]
  let F : ℕ → PowerSeries ℤ := fun i =>
    1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)
  change ∑ p : k.Partition, p.parts.toFinsupp.prod (fun _ c => (c : ℤ)) =
    ∑ g ∈ (Finset.Icc 1 d).finsuppAntidiag k, ∏ i ∈ Finset.Icc 1 d, (F i).coeff (g i)
  refine Finset.sum_of_injOn Nat.Partition.toFinsuppAntidiag
    (Nat.Partition.toFinsuppAntidiag_injective k).injOn ?_ ?_ ?_
  · intro p _
    exact Finset.mem_of_subset
      (Finset.finsuppAntidiag_mono (Finset.Icc_subset_Icc_right hk) k)
      p.toFinsuppAntidiag_mem_finsuppAntidiag
  · intro g hg hg'
    by_contra hne
    have hprod : ∀ i ∈ Finset.Icc 1 d, (F i).coeff (g i) ≠ 0 := by
      intro i hi h0
      exact hne (Finset.prod_eq_zero hi h0)
    have hgle : ∀ i, g i ≤ k := by
      intro i
      have h1 := (Finset.mem_finsuppAntidiag.mp hg).1
      by_cases hi : i ∈ Finset.Icc 1 d
      · exact h1 ▸ Finset.single_le_sum (f := fun j => g j) (fun _ _ => Nat.zero_le _) hi
      · have : g i = 0 := by
          by_contra h
          exact hi ((Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h))
        omega
    have hdvd : ∀ i, i ∣ g i := by
      intro i
      by_cases hi : i ∈ Finset.Icc 1 d
      · have hne0 := hprod i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [coeff_one_add_geom i d (g i) hi1 (le_trans (hgle i) hk)] at hne0
        by_cases h0 : g i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte] at hne0
          by_contra hndvd
          simp [hndvd] at hne0
      · have : g i = 0 := by
          by_contra h
          exact hi ((Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h))
        simp [this]
    have hg0 : g 0 = 0 := by
      by_contra h
      have hmem : (0 : ℕ) ∈ Finset.Icc 1 d :=
        (Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h)
      simp at hmem
    have hgne0 : ∀ i, g i ≠ 0 ↔ i ≠ 0 ∧ i ≤ g i := by
      intro i
      refine ⟨fun h => ⟨fun h0 => h (h0 ▸ hg0), Nat.le_of_dvd (Nat.pos_of_ne_zero h) (hdvd i)⟩,
        fun ⟨h1, h2⟩ => by omega⟩
    apply hg'
    rw [Finset.coe_univ, Set.image_univ, Set.mem_range]
    let gdiv : ℕ →₀ ℕ := Finsupp.mk g.support (fun i => g i / i) (by
      intro i
      simp only [Finsupp.mem_support_iff, ne_eq, Nat.div_eq_zero_iff]
      constructor
      · intro h; push Not; exact (hgne0 i).mp h
      · intro h; push Not at h; exact (hgne0 i).mpr ⟨by omega, h.2⟩)
    refine ⟨Nat.Partition.mk gdiv.toMultiset ?_ ?_, ?_⟩
    · intro i hi
      simp only [gdiv, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hi
      exact Nat.pos_of_ne_zero ((hgne0 i).mp hi).1
    · obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.mp hg
      refine Eq.trans ?_ h1
      have hsum_eq : gdiv.toMultiset.sum = ∑ x ∈ g.support, (g x / x) * x := by
        simp [gdiv, Finsupp.sum_toMultiset, Finsupp.sum]
      rw [hsum_eq]
      apply Finset.sum_subset_zero_on_sdiff h2 (by simp)
      intro x _
      exact Nat.div_mul_cancel (hdvd x)
    · ext x
      simp only [Nat.Partition.toFinsuppAntidiag, Finsupp.coe_mk, Finsupp.count_toMultiset]
      exact Nat.div_mul_cancel (hdvd x)
  · intro p _
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    apply Finset.prod_subset_one_on_sdiff
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [Finset.mem_Icc]
      exact ⟨p.parts_pos hx, le_trans (p.le_of_mem_parts hx) hk⟩
    · intro x hx
      rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx.1).1
      have hval : p.toFinsuppAntidiag x = 0 := by
        simp [Nat.Partition.toFinsuppAntidiag, Multiset.count_eq_zero.mpr hx.2]
      rw [hval, coeff_one_add_geom x d 0 hx1 (Nat.zero_le d)]
      simp
    · intro i hi
      rw [Multiset.mem_toFinset] at hi
      have hi1 : 1 ≤ i := p.parts_pos hi
      have hval : p.toFinsuppAntidiag i = p.parts.count i * i := rfl
      have hle : p.parts.count i * i ≤ k := by
        have h1 := (Finset.mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1
        calc p.parts.count i * i = p.toFinsuppAntidiag i := hval.symm
          _ ≤ ∑ x ∈ Finset.Icc 1 k, p.toFinsuppAntidiag x :=
            Finset.single_le_sum (f := fun x => p.toFinsuppAntidiag x) (fun _ _ => Nat.zero_le _)
              (Finset.mem_Icc.mpr ⟨hi1, p.le_of_mem_parts hi⟩)
          _ = k := h1
      have hne0 : p.parts.count i * i ≠ 0 :=
        Nat.mul_ne_zero (Nat.ne_of_gt (Multiset.count_pos.mpr hi)) (by omega)
      rw [hval, coeff_one_add_geom i d (p.parts.count i * i) hi1 (le_trans hle hk)]
      simp only [hne0, ↓reduceIte, dvd_mul_left, Nat.mul_div_cancel _ (by omega : 0 < i),
        Multiset.toFinsupp_apply]

/-- Key generating function identity: `A1ps * fk 1 * fk 2 * fk 3 = fk 6`. -/
lemma A1ps_mul_fk : A1ps * fk 1 * fk 2 * fk 3 = fk 6 := by
  ext d
  have h1 : (A1ps * fk 1 * fk 2 * fk 3).coeff d =
      (A1ps * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d := by
    refine coeff_mul_eq_of_eq_le (fun j hj => ?_) (fun i hi => fk_coeff_eq_trunc (by omega) hi)
    refine coeff_mul_eq_of_eq_le (fun k hk => ?_) (fun i hi => fk_coeff_eq_trunc (by omega) (le_trans hi hj))
    exact coeff_mul_eq_of_eq_le (fun _ _ => rfl) (fun i hi => fk_coeff_eq_trunc (by omega) (le_trans hi (le_trans hk hj)))
  rw [h1, fk_coeff_eq_trunc (by omega) le_rfl]
  let G : PowerSeries ℤ := ∏ i ∈ Finset.Icc 1 d,
    (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))
  have h2 : (A1ps * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d =
      (G * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d := by
    refine coeff_mul_eq_of_eq_le (fun j hj => ?_) (fun _ _ => rfl)
    refine coeff_mul_eq_of_eq_le (fun k hk => ?_) (fun _ _ => rfl)
    exact coeff_mul_eq_of_eq_le (fun i hi => A1ps_coeff_eq_finite_prod (le_trans hi (le_trans hk hj))) (fun _ _ => rfl)
  rw [h2]
  have hprod_comb : G * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d =
      ∏ i ∈ Finset.Icc 1 d,
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
          (1 - PowerSeries.X ^ (3 * i)) *
          (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))) := by
    unfold G fkTrunc
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hprod_comb]
  have hstep : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → ∀ k ≤ d,
      (∏ i ∈ s, ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
        (1 - PowerSeries.X ^ (3 * i)) *
        (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)))).coeff k =
      (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (6 * i))).coeff k := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro k _; simp
    | insert a s ha ih =>
      intro k hk
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
      have hs1 : ∀ i ∈ s, 1 ≤ i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
      obtain ⟨R, hR⟩ := factor_triple_mul_geom_deriv ((PowerSeries.X : PowerSeries ℤ) ^ a) d
      have hpow : ∀ n : ℕ, ((PowerSeries.X : PowerSeries ℤ) ^ a) ^ n = PowerSeries.X ^ (n * a) := by
        intro n; rw [← pow_mul, mul_comm]
      have hfac_eq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * a)) * (1 - PowerSeries.X ^ (2 * a)) *
          (1 - PowerSeries.X ^ (3 * a)) *
          (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (a * j)) =
          (1 - PowerSeries.X ^ (6 * a)) + PowerSeries.X ^ ((d + 1) * a) * R := by
        have hsum_comm : (∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (a * j)) =
            ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * ((PowerSeries.X : PowerSeries ℤ) ^ a) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpow, mul_comm a j]
        rw [hsum_comm, one_mul]
        simpa only [hpow] using hR
      rw [hfac_eq, add_mul, map_add]
      have hzero : (PowerSeries.X ^ ((d + 1) * a) * R *
          ∏ i ∈ s, ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
            (1 - PowerSeries.X ^ (3 * i)) *
            (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)))).coeff k = 0 := by
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
        have hlt : k < (d + 1) * a := by
          calc k ≤ d := hk
            _ < d + 1 := Nat.lt_succ_self d
            _ = (d + 1) * 1 := (mul_one _).symm
            _ ≤ (d + 1) * a := Nat.mul_le_mul_left _ ha1
        simp [Nat.not_le.mpr hlt]
      rw [hzero, add_zero]
      exact coeff_mul_eq_of_eq_le (fun _ _ => rfl) (fun j hj => ih hs1 j (le_trans hj hk))
  exact hstep (Finset.Icc 1 d) (fun i hi => (Finset.mem_Icc.mp hi).1) d le_rfl



theorem Akps3_mul_fk : Akps 3 * (fk 1 * fk 2 * fk 3) ^ 3 = (fk 6) ^ 3 := by
  rw [Akps_eq_pow, ← mul_pow]
  have h : A1ps * (fk 1 * fk 2 * fk 3) = fk 6 := by
    rw [← mul_assoc, ← mul_assoc]
    exact A1ps_mul_fk
  rw [h]


-- ========== Part 2 ==========


/-- Cancellation for multiplication by a power series with degree-0 coefficient `1`. -/
lemma mul_right_cancel_of_coeff_zero_eq_one {u a b : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : a * u = b * u) : a = b := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd := congr_arg (PowerSeries.coeff d) h
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hd
    have hmem : (d, 0) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (add_zero d)
    have hsplit : ∀ p : PowerSeries ℤ,
        ∑ x ∈ Finset.antidiagonal d, p.coeff x.1 * u.coeff x.2 =
          p.coeff d * u.coeff 0 + ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), p.coeff x.1 * u.coeff x.2 := by
      intro p
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [hsplit a, hsplit b, hu, mul_one, mul_one] at hd
    have hrest : ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), a.coeff x.1 * u.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), b.coeff x.1 * u.coeff x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_ne : x ≠ (d, 0) := Finset.ne_of_mem_erase hx
      have hx_sum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hx1_lt : x.1 < d := by
        by_contra hge
        exact hx_ne (Prod.ext (by omega) (by omega))
      rw [ih x.1 hx1_lt]
    linarith

lemma mul_left_cancel_of_coeff_zero_eq_one {u a b : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : u * a = u * b) : a = b :=
  mul_right_cancel_of_coeff_zero_eq_one hu (by rwa [mul_comm a u, mul_comm b u])

/-- Power series substitution `p(X^k)` for `k ≥ 1`. -/
noncomputable def substPow (k : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if k ∣ d then p.coeff (d / k) else 0

lemma substPow_coeff (k : ℕ) (p : PowerSeries ℤ) (d : ℕ) :
    (substPow k p).coeff d = if k ∣ d then p.coeff (d / k) else 0 :=
  PowerSeries.coeff_mk _ _

lemma substPow_coeff_mul {k : ℕ} (hk : 0 < k) (p : PowerSeries ℤ) (m : ℕ) :
    (substPow k p).coeff (k * m) = p.coeff m := by
  rw [substPow_coeff]
  simp [hk]

lemma substPow_add (k : ℕ) (p q : PowerSeries ℤ) :
    substPow k (p + q) = substPow k p + substPow k q := by
  ext d; simp only [substPow_coeff, map_add]; split_ifs <;> simp

lemma substPow_sub (k : ℕ) (p q : PowerSeries ℤ) :
    substPow k (p - q) = substPow k p - substPow k q := by
  ext d; simp only [substPow_coeff, map_sub]; split_ifs <;> simp

lemma substPow_mul {k : ℕ} (hk : 0 < k) (p q : PowerSeries ℤ) :
    substPow k (p * q) = substPow k p * substPow k q := by
  ext d
  rw [substPow_coeff]
  by_cases hd : k ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    let emb : ℕ × ℕ → ℕ × ℕ := fun xy => (k * xy.1, k * xy.2)
    have hinj : Function.Injective emb := by
      intro a b hab
      simp only [emb, Prod.mk.injEq] at hab
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk hab.1) (Nat.eq_of_mul_eq_mul_left hk hab.2)
    refine Finset.sum_of_injOn emb hinj.injOn ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hxy ⊢
      simp only [emb]; nlinarith
    · intro xy hxy hnot
      rw [substPow_coeff, substPow_coeff]
      by_cases h1 : k ∣ xy.1
      · by_cases h2 : k ∣ xy.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          rw [Set.mem_image]
          refine ⟨(a, b), ?_, by ext <;> simp [emb, ← ha, ← hb]⟩
          rw [Finset.mem_coe, Finset.mem_antidiagonal]
          have hsum := Finset.mem_antidiagonal.mp hxy
          have : k * (a + b) = k * m := by linarith
          exact Nat.eq_of_mul_eq_mul_left hk this
        · simp [h2]
      · simp [h1]
    · intro xy _
      simp only [emb, substPow_coeff_mul hk]
  · simp only [hd, ↓reduceIte]
    symm
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy => ?_
    rw [substPow_coeff, substPow_coeff]
    have hsum := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : k ∣ xy.1
    · have h2 : ¬ k ∣ xy.2 := fun h2 => hd (hsum ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

lemma substPow_one {k : ℕ} (hk : 0 < k) : substPow k 1 = 1 := by
  ext d
  rw [substPow_coeff]
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [PowerSeries.coeff_one, hd, ↓reduceIte]
    split_ifs with h h0
    · exfalso; apply hd
      obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m hk] at h0
      simp [h0]
    · rfl
    · rfl

lemma substPow_X_pow {k : ℕ} (hk : 0 < k) (r : ℕ) :
    substPow k ((PowerSeries.X : PowerSeries ℤ) ^ r) = PowerSeries.X ^ (k * r) := by
  ext d
  rw [substPow_coeff]
  by_cases hd : d = k * r
  · subst hd
    simp [hk]
  · simp only [PowerSeries.coeff_X_pow, hd, ↓reduceIte]
    split_ifs with h h1
    · exfalso; apply hd
      obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m hk] at h1
      rw [h1]
    · rfl
    · rfl

lemma substPow_prod {k : ℕ} (hk : 0 < k) {α : Type*} (s : Finset α) (f : α → PowerSeries ℤ) :
    substPow k (∏ i ∈ s, f i) = ∏ i ∈ s, substPow k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substPow_one hk]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, substPow_mul hk, ih]

lemma substPow_fk {k a : ℕ} (hk : 0 < k) (ha : 1 ≤ a) :
    substPow k (fk a) = fk (k * a) := by
  ext d
  rw [substPow_coeff]
  by_cases hd : k ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hk]
    rw [fk_coeff_eq_trunc (k := a) (d := m) (N := m) ha (le_refl m)]
    rw [fk_coeff_eq_trunc (k := k * a) (d := k * m) (N := k * m) (by nlinarith) (le_refl (k * m))]
    rw [fkTrunc_coeff_eq (k := k * a) (d := k * m) (N := k * m) (by nlinarith) (le_refl _)]
    have hEq : fkTrunc (k * a) (k * m) = substPow k (fkTrunc a (k * m)) := by
      unfold fkTrunc
      rw [substPow_prod hk]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [substPow_sub, substPow_one hk, substPow_X_pow hk, mul_assoc]
    rw [hEq, substPow_coeff_mul hk, fkTrunc_coeff_eq ha (Nat.le_mul_of_pos_left m hk)]

  · simp only [hd, ↓reduceIte]
    rw [fk_coeff_eq_trunc (by nlinarith : 1 ≤ k * a) (le_refl d)]
    have hEq : fkTrunc (k * a) d = substPow k (fkTrunc a d) := by
      unfold fkTrunc
      rw [substPow_prod hk]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [substPow_sub, substPow_one hk, substPow_X_pow hk, mul_assoc]
    rw [hEq, substPow_coeff, ite_eq_right hd]

lemma substPow_inj {k : ℕ} (hk : 0 < k) {p q : PowerSeries ℤ}
    (h : substPow k p = substPow k q) : p = q := by
  ext m
  have := congr_arg (PowerSeries.coeff (k * m)) h
  rwa [substPow_coeff_mul hk, substPow_coeff_mul hk] at this

lemma substPow_pow {k : ℕ} (hk : 0 < k) (p : PowerSeries ℤ) (n : ℕ) :
    substPow k (p ^ n) = (substPow k p) ^ n := by
  induction n with
  | zero => simp [substPow_one hk]
  | succ n ih => rw [pow_succ, pow_succ, substPow_mul hk, ih]

/-- `q`-binomial polynomial in `ℤ⟦X⟧`. -/
noncomputable def qBinom : ℕ → ℕ → PowerSeries ℤ → PowerSeries ℤ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | m + 1, r + 1, t => t ^ (r + 1) * qBinom m (r + 1) t + qBinom m r t

lemma qBinom_eq_zero_of_lt : ∀ (m r : ℕ) (t : PowerSeries ℤ), m < r → qBinom m r t = 0
  | 0, 0, _, h => by omega
  | 0, _ + 1, _, _ => rfl
  | m + 1, 0, _, h => by omega
  | m + 1, r + 1, t, h => by
    simp only [qBinom]
    rw [qBinom_eq_zero_of_lt m (r + 1) t (by omega), qBinom_eq_zero_of_lt m r t (by omega)]
    ring

lemma qBinom_self : ∀ (m : ℕ) (t : PowerSeries ℤ), qBinom m m t = 1
  | 0, _ => rfl
  | m + 1, t => by
    simp only [qBinom]
    rw [qBinom_eq_zero_of_lt m (m + 1) t (by omega), qBinom_self m t]
    ring

/-- Product identity for `qBinom`. -/
lemma qBinom_prod : ∀ (m r : ℕ) (t : PowerSeries ℤ), r ≤ m →
    qBinom m r t * (∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
      ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
  | _, 0, _, _ => by simp [qBinom]
  | 0, r + 1, _, h => by omega
  | m + 1, r + 1, t, h => by
    by_cases hrm : r = m
    · subst hrm
      rw [qBinom_self, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    · have hrlt : r + 1 ≤ m := by omega
      simp only [qBinom, add_mul]
      rw [mul_assoc, qBinom_prod m (r + 1) t hrlt]
      have hsplit_bot : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hprod_bot : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i) =
          (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i) := by
        rw [hsplit_bot, Finset.prod_insert (by simp)]
      rw [hprod_bot]
      rw [show qBinom m r t * ((1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
        (1 - t ^ (r + 1)) * (qBinom m r t * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) by ring]
      rw [qBinom_prod m r t (by omega)]
      have hshift1 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m - (r + 1) + i)) =
          (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
        have h1 : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).image (· + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx
            by_cases hx1 : x = 1
            · left; exact hx1
            · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
        rw [h1, Finset.prod_insert (by simp), Finset.prod_image (by intro a _ b _ hab; dsimp at hab; omega)]
        congr 1
        · congr 2; omega
        · refine Finset.prod_congr rfl fun i hi => ?_
          have := (Finset.mem_Icc.mp hi).1
          congr 2; omega
      have hshift2 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m + 1 - (r + 1) + i)) =
          (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
        rw [hsplit_bot, Finset.prod_insert (by simp)]
        congr 1
        · congr 2; omega
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 2; omega
      rw [hshift1, hshift2]
      have hexp : t ^ (r + 1) * t ^ (m - r) = t ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      calc t ^ (r + 1) * ((1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))) +
            (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
          = (1 - t ^ (r + 1) * t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by ring
        _ = (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by rw [hexp]

/-- Second Pascal identity for `qBinom`. -/
lemma qBinom_pascal1 {m r : ℕ} {t : PowerSeries ℤ} (ht0 : t.coeff 0 = 0) (hr : r ≤ m) :
    qBinom (m + 1) (r + 1) t = qBinom m (r + 1) t + t ^ (m - r) * qBinom m r t := by
  have hprod0 : (∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i)).coeff 0 = 1 := by
    have h1 : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → (∏ i ∈ s, (1 - t ^ i)).coeff 0 = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
        have hta : (1 - t ^ a).coeff 0 = 1 := by
          rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl]
          have : (t ^ a).coeff 0 = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
              ht0, zero_pow (by omega)]
          linarith
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hta,
          ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)), one_mul]
    exact h1 _ (fun i hi => (Finset.mem_Icc.mp hi).1)
  apply mul_right_cancel_of_coeff_zero_eq_one hprod0
  rw [qBinom_prod (m + 1) (r + 1) t (by omega), add_mul]
  by_cases hrm : r = m
  · subst hrm
    rw [qBinom_eq_zero_of_lt r (r + 1) t (by omega), zero_mul, zero_add, Nat.sub_self, Nat.sub_self,
      pow_zero, one_mul, qBinom_self, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · have hrlt : r + 1 ≤ m := by omega
    rw [qBinom_prod m (r + 1) t hrlt]
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_bot : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i) =
        (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i) := by
      rw [hsplit, Finset.prod_insert (by simp)]
    rw [hprod_bot]
    rw [show t ^ (m - r) * qBinom m r t * ((1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
      t ^ (m - r) * (1 - t ^ (r + 1)) * (qBinom m r t * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) by ring]
    rw [qBinom_prod m r t (by omega)]
    have hshift1 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m - (r + 1) + i)) =
        (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
      have h1 : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).image (· + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · left; exact hx1
          · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
      rw [h1, Finset.prod_insert (by simp), Finset.prod_image (by intro a _ b _ hab; dsimp at hab; omega)]
      congr 1
      · congr 2; omega
      · refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_Icc.mp hi).1
        congr 2; omega
    have hshift2 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m + 1 - (r + 1) + i)) =
        (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      · congr 2; omega
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 2; omega
    rw [hshift1, hshift2]
    have hexp : t ^ (m - r) * t ^ (r + 1) = t ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
        = (1 - t ^ (m - r) * t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by rw [hexp]
      _ = (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) +
            t ^ (m - r) * (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by ring

/-- Signed-index wrapper for `qBinom`. -/
noncomputable def qBinomZ (m : ℕ) (r : ℤ) (t : PowerSeries ℤ) : PowerSeries ℤ :=
  if r < 0 then 0 else qBinom m r.toNat t

lemma qBinomZ_of_neg {m : ℕ} {r : ℤ} {t : PowerSeries ℤ} (hr : r < 0) :
    qBinomZ m r t = 0 := ite_eq_left hr

lemma qBinomZ_of_gt {m : ℕ} {r : ℤ} {t : PowerSeries ℤ} (hr : (m : ℤ) < r) :
    qBinomZ m r t = 0 := by
  unfold qBinomZ
  rw [ite_eq_right (by omega)]
  exact qBinom_eq_zero_of_lt m r.toNat t (by omega)

/-- Two-step Cauchy recurrence for `qBinomZ (2*(N+1)) r`. -/
lemma qBinomZ_cauchy_step {t : PowerSeries ℤ} (ht0 : t.coeff 0 = 0) (N : ℕ) (r : ℕ)
    (hr : r ≤ 2 * (N + 1)) :
    qBinom (2 * (N + 1)) r t =
      (1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) t +
      t ^ r * qBinomZ (2 * N) (r : ℤ) t +
      t ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) t := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [qBinom, qBinomZ, Nat.cast_zero]
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    simp [qBinom]
  · by_cases hr1 : r = 1
    · subst hr1
      simp only [qBinomZ, Nat.cast_one]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have h0 : ((1 : ℤ) - 1).toNat = 0 := rfl
      have h1 : (1 : ℤ).toNat = 1 := rfl
      rw [h0, h1]
      have hp : qBinom (2 * (N + 1)) 1 t = qBinom (2 * N + 1) 1 t + t ^ (2 * N + 1) * qBinom (2 * N + 1) 0 t := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
        exact qBinom_pascal1 ht0 (by omega)
      rw [hp]
      simp only [qBinom]
      ring
    · by_cases hrtop : r = 2 * (N + 1)
      · subst hrtop
        rw [qBinom_self, qBinomZ_of_gt (by omega), qBinomZ_of_gt (by omega)]
        simp only [qBinomZ]
        rw [ite_eq_right (by omega)]
        have htop : ((2 * (N + 1) : ℕ) - 2 : ℤ).toNat = 2 * N := by omega
        rw [htop, qBinom_self, Nat.sub_self, pow_zero]
        ring
      · -- 2 ≤ r ≤ 2*N + 1
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        obtain ⟨r'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' ≠ 0)
        simp only [qBinomZ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have h1 : (((r'' + 1 + 1 : ℕ) : ℤ) - 1).toNat = r'' + 1 := by omega
        have h2 : ((r'' + 1 + 1 : ℕ) : ℤ).toNat = r'' + 2 := by omega
        have h3 : (((r'' + 1 + 1 : ℕ) : ℤ) - 2).toNat = r'' := by omega
        rw [h1, h2, h3]
        have hp1 : qBinom (2 * (N + 1)) (r'' + 2) t =
            qBinom (2 * N + 1) (r'' + 2) t + t ^ (2 * N - r'') * qBinom (2 * N + 1) (r'' + 1) t := by
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
          have := qBinom_pascal1 (m := 2 * N + 1) (r := r'' + 1) ht0 (by omega)
          rwa [show 2 * N + 1 - (r'' + 1) = 2 * N - r'' by omega] at this
        have hp2 : qBinom (2 * N + 1) (r'' + 2) t =
            t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t + qBinom (2 * N) (r'' + 1) t := rfl
        have hp3 : qBinom (2 * N + 1) (r'' + 1) t =
            t ^ (r'' + 1) * qBinom (2 * N) (r'' + 1) t + qBinom (2 * N) r'' t := rfl
        rw [hp1, hp2, hp3, show 2 * (N + 1) - (r'' + 1 + 1) = 2 * N - r'' by omega]
        have hexp : t ^ (2 * N - r'') * t ^ (r'' + 1) = t ^ (2 * N + 1) := by
          rw [← pow_add]; congr 1; omega
        calc t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t + qBinom (2 * N) (r'' + 1) t +
              t ^ (2 * N - r'') * (t ^ (r'' + 1) * qBinom (2 * N) (r'' + 1) t + qBinom (2 * N) r'' t)
            = (1 + t ^ (2 * N - r'') * t ^ (r'' + 1)) * qBinom (2 * N) (r'' + 1) t +
              t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t +
              t ^ (2 * N - r'') * qBinom (2 * N) r'' t := by ring
          _ = _ := by rw [hexp]

/-- Finite Jacobi Triple Product in `ℤ⟦X⟧` indexed by `r ∈ range (2*N + 1)` (where `k = r - N`). -/
lemma finite_jtp_range (q z zInv : PowerSeries ℤ) (hq0 : q.coeff 0 = 0) (hz : z * zInv = 1) :
    ∀ N : ℕ,
      (∏ n ∈ Finset.Icc 1 N, (1 + z * q ^ (2 * n - 1)) * (1 + zInv * q ^ (2 * n - 1))) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) := by
  have ht0 : (q ^ 2).coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hq0]
    simp
  let zp : ℤ → PowerSeries ℤ := fun k => if 0 ≤ k then z ^ k.toNat else zInv ^ (-k).toNat
  have hzp_eq : ∀ (N r : ℕ), zp ((r : ℤ) - N) = if N ≤ r then z ^ (r - N) else zInv ^ (N - r) := by
    intro N r
    dsimp only [zp]
    by_cases h : N ≤ r
    · rw [ite_eq_left (by omega), ite_eq_left h]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right h]; congr 1; omega
  have hzp_add1 : ∀ k : ℤ, z * zp k = zp (k + 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_left (by omega), show (k + 1).toNat = k.toNat + 1 by omega, pow_succ']
    · by_cases hk1 : k = -1
      · subst hk1; simp [hz]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-k).toNat ≠ 0)
        rw [show (-(k + 1)).toNat = m by omega, hm, pow_succ', ← mul_assoc, hz, one_mul]
  have hzp_sub1 : ∀ k : ℤ, zInv * zp k = zp (k - 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 < k
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.toNat ≠ 0)
      rw [show (k - 1).toNat = m by omega, hm, pow_succ', ← mul_assoc, mul_comm zInv z, hz, one_mul]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ']
  intro N
  induction N with
  | zero => simp [qBinom]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih]
    have hfac : (1 + z * q ^ (2 * (N + 1) - 1)) * (1 + zInv * q ^ (2 * (N + 1) - 1)) =
        (1 + (q ^ 2) ^ (2 * N + 1)) + z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by
      rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
      calc (1 + z * q ^ (2 * N + 1)) * (1 + zInv * q ^ (2 * N + 1))
          = 1 + (z * zInv) * (q ^ (2 * N + 1) * q ^ (2 * N + 1)) +
            z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by ring
        _ = (1 + (q ^ 2) ^ (2 * N + 1)) + z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by
            rw [hz, one_mul, ← pow_add, ← pow_mul]; congr 1; congr 1; congr 1; ring
    rw [hfac]
    have hlhs : ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) =
        ∑ r ∈ Finset.range (2 * N + 1),
          zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    have hrhs : ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) * qBinom (2 * (N + 1)) r (q ^ 2) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) * qBinom (2 * (N + 1)) r (q ^ 2) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    rw [hlhs, hrhs, add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    let S := Finset.range (2 * (N + 1) + 1)
    have hsum0 : ∑ r ∈ Finset.range (2 * N + 1),
          (1 + (q ^ 2) ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((1 + (q ^ 2) ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            (1 + (q ^ 2) ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((1 + (q ^ 2) ^ (2 * N + 1)) * qBinomZ (2 * N) ((j : ℤ) - 1) (q ^ 2)) := by
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : ((r + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = (r : ℤ) - N := by push_cast; ring
        have hqb : qBinomZ (2 * N) (((r + 1 : ℕ) : ℤ) - 1) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; congr 1; omega
        rw [hsub, hqb]; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 1) (q ^ 2) = 0 := by
        by_cases hj0 : j = 0
        · subst hj0; exact qBinomZ_of_neg (by omega)
        · exact qBinomZ_of_gt (by
            by_contra hle; exact hnot (j - 1) (by omega) (by omega))
      rw [hz0]; ring
    have hsum1 : ∑ r ∈ Finset.range (2 * N + 1),
          z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((q ^ 2) ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 2),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((q ^ 2) ^ (2 * (N + 1) - j) * qBinomZ (2 * N) ((j : ℤ) - 2) (q ^ 2)) := by
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrb := Finset.mem_range.mp hr
        have hqb : qBinomZ (2 * N) (((r + 2 : ℕ) : ℤ) - 2) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; congr 1; omega
        rw [hqb, show ((r + 2 : ℕ) : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) + 1 by push_cast; ring]
        rw [show z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          (z * zp ((r : ℤ) - N)) * (q ^ (2 * N + 1) * q ^ (((r : ℤ) - N).natAbs ^ 2)) * qBinom (2 * N) r (q ^ 2) by ring]
        rw [hzp_add1, ← pow_add, ← pow_mul]
        have hexp : 2 * N + 1 + ((r : ℤ) - N).natAbs ^ 2 = (((r : ℤ) - N) + 1).natAbs ^ 2 + 2 * (2 * (N + 1) - (r + 2)) := by
          zify
          rw [show ((2 * (N + 1) - (r + 2) : ℕ) : ℤ) = 2 * N - r by omega, sq_abs, sq_abs]
          ring
        rw [hexp, pow_add]; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 2) (q ^ 2) = 0 := by
        by_cases hj2 : j < 2
        · exact qBinomZ_of_neg (by omega)
        · exfalso; exact hnot (j - 2) (by omega) (by omega)
      rw [hz0]; ring
    have hsum2 : ∑ r ∈ Finset.range (2 * N + 1),
          zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((q ^ 2) ^ r * qBinomZ (2 * N) (r : ℤ) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ Finset.range (2 * N + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((q ^ 2) ^ j * qBinomZ (2 * N) (j : ℤ) (q ^ 2)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hqb : qBinomZ (2 * N) (r : ℤ) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; simp
        rw [hqb, show (r : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) - 1 by push_cast; ring]
        rw [show zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          (zInv * zp ((r : ℤ) - N)) * (q ^ (2 * N + 1) * q ^ (((r : ℤ) - N).natAbs ^ 2)) * qBinom (2 * N) r (q ^ 2) by ring]
        rw [hzp_sub1, ← pow_add, ← pow_mul]
        have hexp : 2 * N + 1 + ((r : ℤ) - N).natAbs ^ 2 = (((r : ℤ) - N) - 1).natAbs ^ 2 + 2 * r := by
          zify
          rw [sq_abs, sq_abs]
          ring
        rw [hexp, pow_add]; ring

      rw [hre]
      refine Finset.sum_subset (by intro j hj; simp only [S, Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range] at hj hnot
      rw [qBinomZ_of_gt (by omega)]; ring
    rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrb : r ≤ 2 * (N + 1) := by simp only [S, Finset.mem_range] at hr; omega
    rw [qBinomZ_cauchy_step ht0 N r hrb]
    ring


-- ========== Part 3 ==========


/-! Part 2b: Generalized Shifted Finite JTP, X-adic Limit, and the 4 Theta Identities -/

/-- For `b ≤ a` and any `k : ℤ`, `a * k ^ 2 + b * k ≥ 0`. -/
lemma quad_nonneg {a b : ℕ} (hba : b ≤ a) (k : ℤ) :
    0 ≤ (a : ℤ) * k ^ 2 + (b : ℤ) * k := by
  have h1 : |k| ≤ k ^ 2 := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]
      have : 0 ≤ k * (k - 1) := by
        rcases eq_or_lt_of_le hk with rfl | hpos
        · simp
        · exact mul_nonneg hk (by omega)
      nlinarith
    · rw [abs_of_neg hk]
      have : 0 ≤ (-k) * (-k - 1) := mul_nonneg (by omega) (by omega)
      nlinarith
  have h2 : -(b : ℤ) * |k| ≤ (b : ℤ) * k := by
    have : -|k| ≤ k := neg_abs_le k
    nlinarith
  have h3 : (b : ℤ) * |k| ≤ (a : ℤ) * k ^ 2 := by
    have hba' : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
    have hka : (0 : ℤ) ≤ |k| := abs_nonneg k
    calc (b : ℤ) * |k| ≤ (a : ℤ) * |k| := mul_le_mul_of_nonneg_right hba' hka
      _ ≤ (a : ℤ) * k ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Shifted finite JTP in any commutative ring with a ring hom from `PowerSeries ℤ`. -/
lemma finite_jtp_shift_ring {R : Type*} [CommRing R] (φ : PowerSeries ℤ →+* R)
    {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) (z zInv : R) (hz : z * zInv = 1) (N : ℕ) :
    ∏ n ∈ Finset.Icc 1 N,
      (1 + z * φ (PowerSeries.X ^ (a * (2 * n - 1) + b))) *
      (1 + zInv * φ (PowerSeries.X ^ (a * (2 * n - 1) - b))) =
    ∑ r ∈ Finset.range (2 * N + 1),
      (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
        φ (PowerSeries.X ^ (((a : ℤ) * ((r : ℤ) - N) ^ 2 + (b : ℤ) * ((r : ℤ) - N)).toNat) *
           qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) := by
  have ht0 : ((PowerSeries.X : PowerSeries ℤ) ^ (2 * a)).coeff 0 = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp [show 0 ≠ 2 * a by omega]
  let zp : ℤ → R := fun k => if 0 ≤ k then z ^ k.toNat else zInv ^ (-k).toNat
  let e : ℤ → ℕ := fun k => ((a : ℤ) * k ^ 2 + (b : ℤ) * k).toNat
  have he_cast : ∀ k : ℤ, (e k : ℤ) = (a : ℤ) * k ^ 2 + (b : ℤ) * k := fun k =>
    Int.toNat_of_nonneg (quad_nonneg hba k)
  have hzp_eq : ∀ (M r : ℕ),
      (if M ≤ r then z ^ (r - M) else zInv ^ (M - r)) = zp ((r : ℤ) - M) := by
    intro M r; dsimp only [zp]
    by_cases h : M ≤ r
    · rw [ite_eq_left h, ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]; congr 1; omega
  have hzp_add1 : ∀ k : ℤ, z * zp k = zp (k + 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, ite_eq_left (by omega), show (k + 1).toNat = k.toNat + 1 by omega, pow_succ']
    · by_cases hk1 : k = -1
      · subst hk1; simp [hz]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-k).toNat ≠ 0)
        rw [show (-(k + 1)).toNat = m by omega, hm, pow_succ', ← mul_assoc, hz, one_mul]
  have hzp_sub1 : ∀ k : ℤ, zInv * zp k = zp (k - 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 < k
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.toNat ≠ 0)
      rw [show (k - 1).toNat = m by omega, hm, pow_succ', ← mul_assoc, mul_comm zInv z, hz, one_mul]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ']
  induction N with
  | zero =>
    simp [qBinom, map_one]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih]
    have hfac : (1 + z * φ (PowerSeries.X ^ (a * (2 * (N + 1) - 1) + b))) *
        (1 + zInv * φ (PowerSeries.X ^ (a * (2 * (N + 1) - 1) - b))) =
        φ (1 + (PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
        z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
        zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by
      rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
      rw [map_add, map_one]
      have hmulX : φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
          φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) =
          φ ((PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) := by
        rw [← map_mul, ← pow_add, ← pow_mul]
        congr 2
        have hb1 : b ≤ a * (2 * N + 1) := le_trans hba (Nat.le_mul_of_pos_right a (by omega))
        zify [hb1]; ring
      calc (1 + z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b))) *
            (1 + zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)))
          = 1 + (z * zInv) * (φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
              φ (PowerSeries.X ^ (a * (2 * N + 1) - b))) +
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by ring
        _ = 1 + φ ((PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by rw [hz, one_mul, hmulX]
    rw [hfac]
    have hlhs : ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * N + 1),
          zp ((r : ℤ) - N) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    have hrhs : ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          zp ((r : ℤ) - (N + 1 : ℕ)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a))) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    change (φ (1 + (PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
        z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
        zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b))) *
        ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a)))
    rw [hlhs, hrhs, add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    let S := Finset.range (2 * (N + 1) + 1)
    let t : PowerSeries ℤ := PowerSeries.X ^ (2 * a)
    have hsum0 : ∑ r ∈ Finset.range (2 * N + 1),
          φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * ((1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * ((1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((j : ℤ) - 1) t)) := by
        rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : ((r + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = (r : ℤ) - N := by push_cast; ring
        have hqb : qBinomZ (2 * N) (((r + 1 : ℕ) : ℤ) - 1) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; congr 1; omega
        rw [hsub, hqb]
        rw [show φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          zp ((r : ℤ) - N) * (φ (1 + t ^ (2 * N + 1)) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [← map_mul]; congr 2; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 1) t = 0 := by
        by_cases hj0 : j = 0
        · subst hj0; exact qBinomZ_of_neg (by omega)
        · exact qBinomZ_of_gt (by by_contra hle; exact hnot (j - 1) (by omega) (by omega))
      rw [hz0, mul_zero, mul_zero, map_zero, mul_zero]
    have hsum1 : ∑ r ∈ Finset.range (2 * N + 1),
          z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * (t ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
              (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 2),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * (t ^ (2 * (N + 1) - j) * qBinomZ (2 * N) ((j : ℤ) - 2) t)) := by
        rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrb := Finset.mem_range.mp hr
        have hqb : qBinomZ (2 * N) (((r + 2 : ℕ) : ℤ) - 2) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; congr 1; omega
        rw [hqb, show ((r + 2 : ℕ) : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) + 1 by push_cast; ring]
        rw [show z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          (z * zp ((r : ℤ) - N)) * (φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [hzp_add1, ← map_mul]
        congr 2
        dsimp only [t]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_add]
        congr 2
        have hexp : a * (2 * N + 1) + b + e ((r : ℤ) - N) =
            e (((r : ℤ) - N) + 1) + 2 * a * (2 * (N + 1) - (r + 2)) := by
          zify
          rw [he_cast, he_cast, show ((2 * (N + 1) - (r + 2) : ℕ) : ℤ) = 2 * N - r by omega]
          ring
        exact hexp
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 2) t = 0 := by
        by_cases hj2 : j < 2
        · exact qBinomZ_of_neg (by omega)
        · exfalso; exact hnot (j - 2) (by omega) (by omega)
      rw [hz0, mul_zero, mul_zero, map_zero, mul_zero]
    have hsum2 : ∑ r ∈ Finset.range (2 * N + 1),
          zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * (t ^ r * qBinomZ (2 * N) (r : ℤ) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
              (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ Finset.range (2 * N + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * (t ^ j * qBinomZ (2 * N) (j : ℤ) t)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hqb : qBinomZ (2 * N) (r : ℤ) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [ite_eq_right (by omega)]; simp
        rw [hqb, show (r : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) - 1 by push_cast; ring]
        rw [show zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          (zInv * zp ((r : ℤ) - N)) * (φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [hzp_sub1, ← map_mul]
        congr 2
        dsimp only [t]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_add]
        congr 2
        have hb1 : b ≤ a * (2 * N + 1) := le_trans hba (Nat.le_mul_of_pos_right a (by omega))
        have hexp : a * (2 * N + 1) - b + e ((r : ℤ) - N) =
            e (((r : ℤ) - N) - 1) + 2 * a * r := by
          zify [hb1]
          rw [he_cast, he_cast]
          ring
        exact hexp
      rw [hre]
      refine Finset.sum_subset (by intro j hj; dsimp only [S]; simp only [Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range] at hj hnot
      rw [qBinomZ_of_gt (by omega), mul_zero, mul_zero, map_zero, mul_zero]
    rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrb : r ≤ 2 * (N + 1) := by simp only [S, Finset.mem_range] at hr; omega
    rw [← mul_add, ← mul_add, ← map_add, ← map_add, ← mul_add, ← mul_add]
    congr 2
    rw [qBinomZ_cauchy_step ht0 N r hrb]; ring

/-! X-adic truncation helpers -/

lemma coeff_mul_congr {d : ℕ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (hp : ∀ j ≤ d, p₁.coeff j = p₂.coeff j)
    (hq : ∀ j ≤ d, q₁.coeff j = q₂.coeff j) :
    ∀ j ≤ d, (p₁ * q₁).coeff j = (p₂ * q₂).coeff j := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [hp xy.1 (by omega), hq xy.2 (by omega)]

lemma coeff_cancel_of_coeff_zero_eq_one {d : ℕ} {u p q : PowerSeries ℤ}
    (hu0 : u.coeff 0 = 1)
    (h : ∀ j ≤ d, (p * u).coeff j = (q * u).coeff j) :
    ∀ j ≤ d, p.coeff j = q.coeff j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hmul := h j hj
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hsplit : ∀ f : PowerSeries ℤ,
        ∑ xy ∈ Finset.antidiagonal j, f.coeff xy.1 * u.coeff xy.2 =
          f.coeff j * u.coeff 0 +
          ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), f.coeff xy.1 * u.coeff xy.2 := fun f =>
      (Finset.add_sum_erase (Finset.antidiagonal j) (fun xy : ℕ × ℕ => f.coeff xy.1 * u.coeff xy.2)
        (a := (j, 0)) (Finset.mem_antidiagonal.mpr (add_zero j))).symm
    rw [hsplit p, hsplit q, hu0, mul_one, mul_one] at hmul
    have hrest : ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), p.coeff xy.1 * u.coeff xy.2 =
        ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), q.coeff xy.1 * u.coeff xy.2 := by
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hne : xy ≠ (j, 0) := (Finset.mem_erase.mp hxy).1
      have hsum : xy.1 + xy.2 = j := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hxy).2
      have hlt : xy.1 < j := by
        by_contra hge
        have h1 : xy.1 = j := by omega
        have h2 : xy.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [ih xy.1 hlt (by omega)]
    linarith

lemma fkTrunc_mul_qBinom {a m r : ℕ} (hr : r ≤ m) :
    qBinom m r (PowerSeries.X ^ a) * fkTrunc a r * fkTrunc a (m - r) = fkTrunc a m := by
  have h1 := qBinom_prod m r (PowerSeries.X ^ a) hr
  have hfk : ∀ n : ℕ, fkTrunc a n = ∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X ^ a) ^ i) := by
    intro n; unfold fkTrunc
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
  rw [hfk r, hfk (m - r), hfk m, h1]
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 (m - r) ∪ (Finset.Icc 1 r).image (fun i => m - r + i) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x ≤ m - r
      · left; exact ⟨hx.1, hle⟩
      · right; exact ⟨x - (m - r), ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 (m - r)) ((Finset.Icc 1 r).image (fun i => m - r + i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hx2; omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
  ring

lemma qBinom_mul_fk_coeff_eq {a d m r : ℕ} (ha : 1 ≤ a)
    (hr : r ≤ m) (hr1 : d ≤ r) (hr2 : d ≤ m - r) :
    ∀ j ≤ d, (qBinom m r (PowerSeries.X ^ a) * fk a).coeff j = (1 : PowerSeries ℤ).coeff j := by
  have hm : d ≤ m := by omega
  have hmul : ∀ j ≤ d, (qBinom m r (PowerSeries.X ^ a) * fk a * fk a).coeff j =
      ((1 : PowerSeries ℤ) * fk a).coeff j := by
    intro j hj
    rw [one_mul]
    have hstep1 : (qBinom m r (PowerSeries.X ^ a) * fk a * fk a).coeff j =
        (qBinom m r (PowerSeries.X ^ a) * fkTrunc a r * fkTrunc a (m - r)).coeff j := by
      have hA := coeff_mul_congr (d := d)
        (p₁ := qBinom m r (PowerSeries.X ^ a)) (p₂ := qBinom m r (PowerSeries.X ^ a))
        (q₁ := fk a) (q₂ := fkTrunc a r)
        (fun _ _ => rfl)
        (fun i hi => fk_coeff_eq_trunc (k := a) (d := i) (N := r) ha (by omega))
      have hB := coeff_mul_congr (d := d)
        (q₁ := fk a) (q₂ := fkTrunc a (m - r)) hA
        (fun i hi => fk_coeff_eq_trunc (k := a) (d := i) (N := m - r) ha (by omega))
      exact hB j hj
    rw [hstep1, fkTrunc_mul_qBinom hr]
    exact (fk_coeff_eq_trunc (k := a) (d := j) (N := m) ha (by omega)).symm
  have hfk0 : (fk a).coeff 0 = 1 := by
    rw [fk_coeff_eq_trunc (k := a) (d := 0) (N := 0) ha (le_refl 0)]
    simp [fkTrunc]
  exact coeff_cancel_of_coeff_zero_eq_one hfk0 hmul

lemma coeff_X_pow_mul_eq_zero_of_lt {n d : ℕ} (h : d < n) (p : PowerSeries ℤ) :
    ((PowerSeries.X : PowerSeries ℤ) ^ n * p).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [PowerSeries.coeff_X_pow]
  have hne : xy.1 ≠ n := by omega
  simp [hne]

lemma substPow_injective {k : ℕ} (hk : 0 < k) : Function.Injective (substPow k) := by
  intro p q hpq
  ext d
  have h := congr_arg (fun f : PowerSeries ℤ => f.coeff (k * d)) hpq
  simpa [substPow_coeff_mul hk] using h

/-! Definitions of the 4 theta series -/

/-- `φ(-q) = ∑_{n ∈ ℤ} (-1)^n q^(n^2) = 1 + 2 ∑_{k ≥ 1} (-1)^k q^(k^2)`. -/
noncomputable def phiNeg : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (if d = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, if k * k = d then 2 * (-1 : ℤ) ^ k else 0

/-- `ψ(q) = ∑_{k ≥ 0} q^(k(k+1)/2)`. -/
noncomputable def psi : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = d then 1 else 0

/-- `ψ₀(q) = ∑_{k ∈ ℤ} q^(k(3k+1)/2)`. -/
noncomputable def psi0 : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (if d = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k + 1) / 2 = d then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k - 1) / 2 = d then 1 else 0)

/-- `jacobiCube(q) = ∑_{k ≥ 0} (-1)^k (2k+1) q^(k(k+1)/2)`. -/
noncomputable def jacobiCube : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = d then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0

/-! Identity (I3): `fk 1 ^ 2 = fk 2 * phiNeg` -/

lemma fk1_sq_eq_fk2_mul_phiNeg : fk 1 ^ 2 = fk 2 * phiNeg := by
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 1) (b := 0) (by omega) (by omega) (-1 : PowerSeries ℤ) (-1) (by ring) N
  simp only [RingHom.id_apply] at hjtp
  -- Multiply both sides by fk 2 ^ 2
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- Evaluate LHS at coeff d: equals (fk 1 ^ 2).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fk 2 ^ 2)).coeff d =
      (fk 1 ^ 2).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fkTrunc 2 N ^ 2) =
        fkTrunc 1 (2 * N) ^ 2 := by
      unfold fkTrunc
      have hsq : ∏ n ∈ Finset.Icc 1 N,
            (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
            (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0)) =
          (∏ n ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ (2 * n - 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun n _ => by simp [sq]; ring
      rw [hsq, ← mul_pow]
      congr 1
      rw [← Finset.prod_mul_distrib]
      -- Split Icc 1 (2*N) into odds and evens
      have hsplit : Finset.Icc 1 (2 * N) =
          (Finset.Icc 1 N).image (fun n => 2 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 2 * n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
          · right; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
          · left; exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n => 2 * n - 1))
          ((Finset.Icc 1 N).image (fun n => 2 * n)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
        obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
        omega
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
        Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => by simp
    have hfk2_sq : ∀ j ≤ d, (fk 2 ^ 2).coeff j = (fkTrunc 2 N ^ 2).coeff j := by
      rw [sq, sq]
      exact coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_sq d (le_refl d), hprod_eq, sq, sq]
    exact (coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) d (le_refl d)).symm
  -- Evaluate RHS at coeff d: equals (fk 2 * phiNeg).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d =
      (fk 2 * phiNeg).coeff d := by
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2)).coeff d =
        (if ((r : ℤ) - N).natAbs ≤ d then
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      have hexp : ((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat = ((r : ℤ) - N).natAbs ^ 2 := by
        zify; rw [one_mul, zero_mul, add_zero, Int.toNat_of_nonneg (sq_nonneg _), sq_abs]
      have hsign : (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) =
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) := by
        push_cast
        by_cases h : N ≤ r
        · rw [ite_eq_left h]; congr 1; omega
        · rw [ite_eq_right h]; congr 1; omega
      rw [hexp, hsign]
      by_cases hsmall : ((r : ℤ) - N).natAbs ≤ d
      · rw [ite_eq_left hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              (PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            ((((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
        push_cast; rfl
      · rw [ite_eq_right hsmall]
        rw [show (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              (PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) *
              (((((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hlt : d < ((r : ℤ) - N).natAbs := by omega
        nlinarith
    rw [Finset.sum_congr rfl hterm]
    -- Reindex the sum over |r - N| ≤ d into r = N and r = N ± k (k = 1..d)
    rw [mul_comm (fk 2) phiNeg]
    have hphi : (phiNeg * fk 2).coeff d =
        ((1 + ∑ k ∈ Finset.Icc 1 d, (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k)) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      unfold phiNeg
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, map_sum]
      congr 1
      have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 d := Finset.Icc_subset_Icc_right hj
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k) =
          PowerSeries.C ((2 * (-1 : ℤ) ^ k : ℤ)) * PowerSeries.X ^ (k * k) by simp]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hkk : k * k = j
        · simp [hkk]
        · have : j ≠ k * k := Ne.symm hkk
          simp [hkk, this]
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk hnot
        rw [show (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k) =
          PowerSeries.C ((2 * (-1 : ℤ) ^ k : ℤ)) * PowerSeries.X ^ (k * k) by simp]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have hjk : j < k := by omega
        have : j < k * k := by nlinarith [hk.1]
        have : j ≠ k * k := by omega
        simp [this]
    rw [hphi, add_mul, one_mul, Finset.sum_mul, map_add, map_sum]
    -- Match the two finite sums
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if ((r : ℤ) - N).natAbs ≤ d then
            (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
              PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - d) (N + d),
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - d) (N + d) =
        insert N ((Finset.Icc 1 d).image (fun k => N + k) ∪ (Finset.Icc 1 d).image (fun k => N - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        rcases lt_trichotomy r N with hlt | rfl | hgt
        · right; right; exact ⟨N - r, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨r - N, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hN_not_mem : N ∉ (Finset.Icc 1 d).image (fun k => N + k) ∪ (Finset.Icc 1 d).image (fun k => N - k) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro k hk <;> omega
    have hdisj2 : Disjoint ((Finset.Icc 1 d).image (fun k => N + k)) ((Finset.Icc 1 d).image (fun k => N - k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
      obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_insert hN_not_mem, Finset.sum_union hdisj2,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
    simp only [sub_self, Int.natAbs_zero, pow_zero, one_mul, zero_pow (by omega : 2 ≠ 0)]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    have h1 : (((N + k : ℕ) : ℤ) - N).natAbs = k := by omega
    have h2 : (((N - k : ℕ) : ℤ) - N).natAbs = k := by omega
    rw [h1, h2, ← map_add]
    congr 1
    push_cast; ring
  rw [← hlhs, hcoeff, hrhs]


-- ========== Part 4 ==========


/-! Identity (I2): `fk 2 ^ 2 = fk 1 * psi` -/

lemma fk2_sq_eq_fk1_mul_psi : fk 2 ^ 2 = fk 1 * psi := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_pow (by omega), substPow_mul (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  norm_num
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 1) (b := 1) (by omega) (by omega) (1 : PowerSeries ℤ) 1 (by ring) N
  simp only [RingHom.id_apply] at hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- LHS coeff d equals 2 * (fk 4 ^ 2).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) * (fk 2 ^ 2)).coeff d =
      2 * (fk 4 ^ 2).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) *
          (fkTrunc 2 N * fkTrunc 2 (N - 1)) =
        2 * (fkTrunc 4 N * fkTrunc 4 (N - 1)) := by
      rw [Finset.prod_mul_distrib]
      have h1 : ∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) =
          ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n)) := by
        refine Finset.prod_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [one_mul, one_mul, show 2 * n - 1 + 1 = 2 * n by omega]
      have h2 : ∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1)) =
          2 * ∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m)) := by
        have hsplit : Finset.Icc 1 N = insert 1 ((Finset.Icc 1 (N - 1)).image (· + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx
            rcases eq_or_lt_of_le hx.1 with rfl | hgt
            · left; rfl
            · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (N - 1)).image (· + 1) := by
          simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
          intro m hm; omega
        rw [hsplit, Finset.prod_insert hnot,
          Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        have hbase : (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * 1 - 1) - 1)) = 2 := by
          norm_num
        rw [hbase]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [one_mul, one_mul, show 2 * (m + 1) - 1 - 1 = 2 * m by omega]
      rw [h1, h2]
      have hpair : ∀ M : ℕ, (∏ n ∈ Finset.Icc 1 M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) *
          fkTrunc 2 M = fkTrunc 4 M := by
        intro M; unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]; ring
      calc (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) *
            (2 * ∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) *
            (fkTrunc 2 N * fkTrunc 2 (N - 1))
          = 2 * (((∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) * fkTrunc 2 N) *
            ((∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) * fkTrunc 2 (N - 1))) := by ring
        _ = 2 * (fkTrunc 4 N * fkTrunc 4 (N - 1)) := by rw [hpair N, hpair (N - 1)]
    have hfk2_sq : ∀ j ≤ d, (fk 2 ^ 2).coeff j = (fkTrunc 2 N * fkTrunc 2 (N - 1)).coeff j := by
      rw [sq]
      exact coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_sq d (le_refl d), hprod_eq,
      show (2 : PowerSeries ℤ) * (fkTrunc 4 N * fkTrunc 4 (N - 1)) =
        PowerSeries.C (2 : ℤ) * (fkTrunc 4 N * fkTrunc 4 (N - 1)) by simp,
      PowerSeries.coeff_C_mul]
    congr 1
    rw [sq]
    exact (coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) d (le_refl d)).symm
  -- RHS coeff d equals 2 * (fk 2 * substPow 2 psi).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d =
      2 * (fk 2 * substPow 2 psi).coeff d := by
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2)).coeff d =
        (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
          (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      simp only [one_pow, ite_self, one_mul]
      by_cases hsmall : N - (d + 1) ≤ r ∧ r ≤ N + d
      · rw [ite_eq_left hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * (fk 2 ^ 2) =
            (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
      · rw [ite_eq_right hsmall]
        rw [show PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * (fk 2 ^ 2) =
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              (qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) ((r : ℤ) - N)
          simpa using this
        have hgt : (d : ℤ) < ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          rcases not_and_or.mp hsmall with h1 | h2
          · have : (r : ℤ) - N ≤ -(d : ℤ) - 2 := by omega
            nlinarith
          · have : (d : ℤ) + 1 ≤ (r : ℤ) - N := by omega
            nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
            (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - (d + 1)) (N + d),
          (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - (d + 1)) (N + d) =
        (Finset.range (d + 1)).image (fun k => N + k) ∪ (Finset.range (d + 1)).image (fun k => N - 1 - k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        by_cases h : N ≤ r
        · left; exact ⟨r - N, by omega, by omega⟩
        · right; exact ⟨N - 1 - r, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (d + 1)).image (fun k => N + k))
        ((Finset.range (d + 1)).image (fun k => N - 1 - k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1
      obtain ⟨b, _, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_union hdisj,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp at hxy; omega)]
    have heq1 : ∀ k ∈ Finset.range (d + 1),
        ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
      intro k _
      rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
      zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
    have heq2 : ∀ k ∈ Finset.range (d + 1),
        ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hcast : ((N - 1 - k : ℕ) : ℤ) - (N : ℤ) = -((k : ℤ) + 1) := by omega
      have hnn : 0 ≤ (((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N) := by
        have := quad_nonneg (a := 1) (b := 1) (le_refl 1) (((N - 1 - k : ℕ) : ℤ) - N); simpa using this
      zify; rw [Int.toNat_of_nonneg hnn, hcast]; push_cast; ring
    have hs1 : ∑ k ∈ Finset.range (d + 1),
          (PowerSeries.X ^ ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        ∑ k ∈ Finset.range (d + 1), (PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d :=
      Finset.sum_congr rfl fun k hk => by rw [heq1 k hk]
    have hs2 : ∑ k ∈ Finset.range (d + 1),
          (PowerSeries.X ^ ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        ∑ k ∈ Finset.range (d + 1), (PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d :=
      Finset.sum_congr rfl fun k hk => by rw [heq2 k hk]
    rw [hs1, hs2, ← two_mul]
    congr 1
    rw [mul_comm (fk 2)]
    have hpsi : (substPow 2 psi * fk 2).coeff d =
        ((∑ k ∈ Finset.range (d + 1), (PowerSeries.X : PowerSeries ℤ) ^ (k * (k + 1))) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      rw [substPow_coeff, map_sum]
      by_cases h2 : 2 ∣ j
      · rw [ite_eq_left h2]
        obtain ⟨m, rfl⟩ := h2
        unfold psi
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [PowerSeries.coeff_X_pow]
          have htri : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          have hiff : k * (k + 1) / 2 = m ↔ 2 * m = k * (k + 1) := by
            obtain ⟨t, ht⟩ := htri; omega
          by_cases h : k * (k + 1) / 2 = m
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]
        · intro k hk hnot
          simp only [Finset.mem_range] at hk hnot
          rw [PowerSeries.coeff_X_pow]
          have hgt : 2 * m < k * (k + 1) := by nlinarith
          simp [show 2 * m ≠ k * (k + 1) by omega]
      · rw [ite_eq_right h2]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [PowerSeries.coeff_X_pow]
        have htri : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
        have hne : j ≠ k * (k + 1) := by
          intro heq; apply h2; rw [heq]; exact htri
        simp [hne]
    rw [hpsi, Finset.sum_mul, map_sum]
  have h2eq : 2 * (fk 4 ^ 2).coeff d = 2 * (fk 2 * substPow 2 psi).coeff d := by
    rw [← hlhs, hcoeff, hrhs]
  omega

/-! Identity (I4): `fk 1 * fk 6 * psi0 = fk 2 * fk 3 ^ 2` -/

lemma two_dvd_mul_three_sub_one (k : ℕ) (hk : 1 ≤ k) : 2 ∣ k * (3 * k - 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases t with _ | t
    · omega
    · refine ⟨(t + 1) * (6 * t + 5), ?_⟩
      have h1 : 3 * (t + 1 + (t + 1)) - 1 = 6 * t + 5 := by omega
      rw [h1]; ring
  · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
    have h1 : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
    rw [h1]; ring

lemma fk1_fk6_psi0_eq_fk2_fk3_sq : fk 1 * fk 6 * psi0 = fk 2 * fk 3 ^ 2 := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
    substPow_pow (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 6) (fk_coeff_zero 6)
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 3) (b := 1) (by omega) (by omega) (1 : PowerSeries ℤ) 1 (by ring) N
  simp only [RingHom.id_apply] at hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
        (fk 2 * fk 12 * fk 6 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
        (fk 2 * fk 12 * fk 6 ^ 2) :=
    congr_arg (· * (fk 2 * fk 12 * fk 6 ^ 2)) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- LHS coeff d equals (fk 6 * (fk 4 * fk 6 ^ 2)).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
        (fk 2 * fk 12 * fk 6 ^ 2)).coeff d =
      (fk 6 * (fk 4 * fk 6 ^ 2)).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fkTrunc 2 (3 * N) * fkTrunc 12 N) =
        fkTrunc 4 (3 * N) * fkTrunc 6 N := by
      have h12 : fkTrunc 12 N = fkTrunc 6 N * ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n)) := by
        unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [show 12 * n = 6 * n + 6 * n by omega, pow_add]; ring
      have hplus : (∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
            (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n))) =
          ∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) := by
        rw [← Finset.prod_mul_distrib]
        have hsplit : Finset.Icc 1 (3 * N) =
            (Finset.Icc 1 N).image (fun n => 3 * n - 2) ∪
            ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hx
            have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · right; right; exact ⟨x / 3, ⟨by omega, by omega⟩, by omega⟩
            · left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
            · right; left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hd1 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 2))
            ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
          obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
          rcases hx2 with ⟨b, ⟨hb1, _⟩, hb⟩ | ⟨b, ⟨hb1, _⟩, hb⟩ <;> omega
        have hd2 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 1))
            ((Finset.Icc 1 N).image (fun n => 3 * n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
          obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
          obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
          omega
        rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2,
          Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
          Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
          Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega),
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [one_mul, one_mul,
          show 3 * (2 * n - 1) + 1 = 2 * (3 * n - 1) by omega,
          show 3 * (2 * n - 1) - 1 = 2 * (3 * n - 2) by omega,
          show 6 * n = 2 * (3 * n) by omega]
        ring
      have hpair : (∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j))) *
          fkTrunc 2 (3 * N) = fkTrunc 4 (3 * N) := by
        unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show 4 * j = 2 * j + 2 * j by omega, pow_add]; ring
      rw [h12]
      calc (∏ n ∈ Finset.Icc 1 N,
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
            (fkTrunc 2 (3 * N) * (fkTrunc 6 N * ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n))))
          = ((∏ n ∈ Finset.Icc 1 N,
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
              (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n)))) *
            fkTrunc 2 (3 * N) * fkTrunc 6 N := by ring
        _ = (∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j))) *
            fkTrunc 2 (3 * N) * fkTrunc 6 N := by rw [hplus]
        _ = fkTrunc 4 (3 * N) * fkTrunc 6 N := by rw [hpair]
    have hfk2_12 : ∀ j ≤ d, (fk 2 * fk 12).coeff j = (fkTrunc 2 (3 * N) * fkTrunc 12 N).coeff j :=
      coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    have hstep1 : ∀ j ≤ d, ((∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12)).coeff j = (fk 4 * fk 6).coeff j := by
      intro j hj
      rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_12 j hj, hprod_eq]
      exact (coeff_mul_congr (d := d)
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) j hj).symm
    rw [show (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12 * fk 6 ^ 2) =
        ((∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12)) * fk 6 ^ 2 by ring]
    rw [coeff_mul_congr (d := d) hstep1 (fun _ _ => rfl) d (le_refl d)]
    congr 1; ring
  -- RHS coeff d equals (fk 6 * (fk 2 * fk 12 * substPow 2 psi0)).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
        (fk 2 * fk 12 * fk 6 ^ 2)).coeff d =
      (fk 6 * (fk 2 * fk 12 * substPow 2 psi0)).coeff d := by
    rw [show (∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
          (fk 2 * fk 12 * fk 6 ^ 2) =
        ((∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) * fk 6 ^ 2) * (fk 2 * fk 12) by ring]
    rw [show fk 6 * (fk 2 * fk 12 * substPow 2 psi0) = (substPow 2 psi0 * fk 6) * (fk 2 * fk 12) by ring]
    refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3))) * fk 6 ^ 2).coeff j =
        (if ((r : ℤ) - N).natAbs ≤ j then
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      simp only [one_pow, ite_self, one_mul]
      by_cases hsmall : ((r : ℤ) - N).natAbs ≤ j
      · rw [ite_eq_left hsmall]
        have hr1 : j ≤ r := by omega
        have hr2 : j ≤ 2 * N - r := by omega
        rw [show PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2 =
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6) *
              (qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 6) (d := j) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := j) (fun _ _ => rfl) hq j (le_refl j), mul_one]
      · rw [ite_eq_right hsmall]
        rw [show PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2 =
            PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              (qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ (3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 3) (b := 1) (by omega) ((r : ℤ) - N); simpa using this
        have hgt : (j : ℤ) < (3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have habs : (j : ℤ) + 1 ≤ |((r : ℤ) - N)| := by
            rw [← Int.natCast_natAbs]; omega
          rcases le_or_gt 0 ((r : ℤ) - N) with h0 | h0
          · rw [abs_of_nonneg h0] at habs; nlinarith
          · rw [abs_of_neg h0] at habs; nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if ((r : ℤ) - N).natAbs ≤ j then
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j
          else 0) =
        ∑ r ∈ Finset.Icc (N - j) (N + j),
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - j) (N + j) =
        insert N ((Finset.Icc 1 j).image (fun k => N + k) ∪ (Finset.Icc 1 j).image (fun k => N - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        rcases lt_trichotomy r N with hlt | rfl | hgt
        · right; right; exact ⟨N - r, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨r - N, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hN_not_mem : N ∉ (Finset.Icc 1 j).image (fun k => N + k) ∪ (Finset.Icc 1 j).image (fun k => N - k) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro k hk <;> omega
    have hdisj2 : Disjoint ((Finset.Icc 1 j).image (fun k => N + k)) ((Finset.Icc 1 j).image (fun k => N - k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
      obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_insert hN_not_mem, Finset.sum_union hdisj2,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
    have heq_pos : ∀ k ∈ Finset.Icc 1 j,
        ((3 : ℤ) * (((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (3 * k + 1) := by
      intro k _
      rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
      zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
    have heq_neg : ∀ k ∈ Finset.Icc 1 j,
        ((3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N)).toNat = k * (3 * k - 1) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      have hcast : ((N - k : ℕ) : ℤ) - (N : ℤ) = -(k : ℤ) := by omega
      have hnn : 0 ≤ (3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N) := by
        have := quad_nonneg (a := 3) (b := 1) (by omega) (((N - k : ℕ) : ℤ) - N); simpa using this
      zify; rw [Int.toNat_of_nonneg hnn, hcast]
      have hsub : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by omega
      rw [hsub]; ring
    have hsp : ∑ k ∈ Finset.Icc 1 j,
          (PowerSeries.X ^ ((3 : ℤ) * (((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 6).coeff j =
        ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X ^ (k * (3 * k + 1)) * fk 6).coeff j :=
      Finset.sum_congr rfl fun k hk => by rw [heq_pos k hk]
    have hsn : ∑ k ∈ Finset.Icc 1 j,
          (PowerSeries.X ^ ((3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N)).toNat * fk 6).coeff j =
        ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X ^ (k * (3 * k - 1)) * fk 6).coeff j :=
      Finset.sum_congr rfl fun k hk => by rw [heq_neg k hk]
    rw [hsp, hsn]
    simp only [sub_self, zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero, Int.toNat_zero, pow_zero, one_mul]
    have hpsi0 : (substPow 2 psi0 * fk 6).coeff j =
        ((1 + ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1)) +
              ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))) * fk 6).coeff j := by
      refine coeff_mul_congr (d := j) (fun l hl => ?_) (fun _ _ => rfl) j (le_refl j)
      rw [substPow_coeff, map_add, map_add, PowerSeries.coeff_one, map_sum, map_sum]
      by_cases h2 : 2 ∣ l
      · rw [ite_eq_left h2]
        obtain ⟨m, rfl⟩ := h2
        unfold psi0
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have h0 : (if m = 0 then (1 : ℤ) else 0) = if 2 * m = 0 then 1 else 0 := by
          by_cases hm : m = 0 <;> simp [hm]
        rw [h0]
        have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 j := Finset.Icc_subset_Icc_right (by omega)
        have hs1 : ∑ k ∈ Finset.Icc 1 m, (if k * (3 * k + 1) / 2 = m then (1 : ℤ) else 0) =
            ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1))).coeff (2 * m) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [PowerSeries.coeff_X_pow]
            have hev : 2 ∣ k * (3 * k + 1) := by
              rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨t * (6 * t + 1), by ring⟩
              · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
            have hiff : k * (3 * k + 1) / 2 = m ↔ 2 * m = k * (3 * k + 1) := by
              obtain ⟨t, ht⟩ := hev; omega
            by_cases h : k * (3 * k + 1) / 2 = m
            · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
            · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]
          · intro k hk hnot
            simp only [Finset.mem_Icc] at hk hnot
            rw [PowerSeries.coeff_X_pow]
            have hmk : m + 1 ≤ k := by omega
            have hgt : 2 * m < k * (3 * k + 1) := by nlinarith
            simp [show 2 * m ≠ k * (3 * k + 1) by omega]
        have hs2 : ∑ k ∈ Finset.Icc 1 m, (if k * (3 * k - 1) / 2 = m then (1 : ℤ) else 0) =
            ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))).coeff (2 * m) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [PowerSeries.coeff_X_pow]
            have hev := two_dvd_mul_three_sub_one k hk1
            have hiff : k * (3 * k - 1) / 2 = m ↔ 2 * m = k * (3 * k - 1) := by
              obtain ⟨t, ht⟩ := hev; omega
            by_cases h : k * (3 * k - 1) / 2 = m
            · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
            · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc))]
          · intro k hk hnot
            simp only [Finset.mem_Icc] at hk hnot
            rw [PowerSeries.coeff_X_pow]
            have hmk : m + 1 ≤ k := by omega
            have h3k : 2 ≤ 3 * k - 1 := by omega
            have hgt : 2 * m < k * (3 * k - 1) := by nlinarith
            simp [show 2 * m ≠ k * (3 * k - 1) by omega]
        rw [hs1, hs2]
      · rw [ite_eq_right h2]
        symm
        have h0 : (if l = 0 then (1 : ℤ) else 0) = 0 := by
          have : l ≠ 0 := fun hl => h2 (hl ▸ dvd_zero 2)
          simp [this]
        have hs1 : ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1))).coeff l = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [PowerSeries.coeff_X_pow]
          have hev : 2 ∣ k * (3 * k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (6 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
          have hne : l ≠ k * (3 * k + 1) := fun h => h2 (h ▸ hev)
          simp [hne]
        have hs2 : ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))).coeff l = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [PowerSeries.coeff_X_pow]
          have hev := two_dvd_mul_three_sub_one k hk1
          have hne : l ≠ k * (3 * k - 1) := fun h => h2 (h ▸ hev)
          simp [hne]
        rw [h0, hs1, hs2]; ring
    rw [hpsi0, add_mul, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul, map_add, map_add, map_sum, map_sum]
    ring
  rw [← hrhs, ← hcoeff, hlhs]

/-! Dual Numbers over `PowerSeries ℤ` and Identity (I1): `fk 1 ^ 3 = jacobiCube` -/

structure DualPS where
  val : PowerSeries ℤ
  deriv : PowerSeries ℤ

lemma DualPS.ext_iff (x y : DualPS) : x = y ↔ x.val = y.val ∧ x.deriv = y.deriv := by
  cases x; cases y; simp

noncomputable instance instCommRingDualPS : CommRing DualPS where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.val + y.val, x.deriv + y.deriv⟩
  neg x := ⟨-x.val, -x.deriv⟩
  sub x y := ⟨x.val - y.val, x.deriv - y.deriv⟩
  mul x y := ⟨x.val * y.val, x.val * y.deriv + x.deriv * y.val⟩
  nsmul n x := ⟨n • x.val, n • x.deriv⟩
  zsmul n x := ⟨n • x.val, n • x.deriv⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by cases a; cases b; cases c; rw [DualPS.ext_iff]; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_add _, zero_add _⟩
  add_zero a := by cases a; rw [DualPS.ext_iff]; exact ⟨add_zero _, add_zero _⟩
  add_comm a b := by cases a; cases b; rw [DualPS.ext_iff]; exact ⟨add_comm _ _, add_comm _ _⟩
  neg_add_cancel a := by cases a; rw [DualPS.ext_iff]; exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg a b := by cases a; cases b; rw [DualPS.ext_iff]; exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  mul_assoc a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_assoc a1 b1 c1
    · change a1 * b1 * c2 + (a1 * b2 + a2 * b1) * c1 = a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1); ring
  one_mul a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact one_mul a1
    · change 1 * a2 + 0 * a1 = a2; ring
  mul_one a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_one a1
    · change a1 * 0 + a2 * 1 = a2; ring
  left_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact left_distrib a1 b1 c1
    · change a1 * (b2 + c2) + a2 * (b1 + c1) = a1 * b2 + a2 * b1 + (a1 * c2 + a2 * c1); ring
  right_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact right_distrib a1 b1 c1
    · change (a1 + b1) * c2 + (a2 + b2) * c1 = a1 * c2 + a2 * c1 + (b1 * c2 + b2 * c1); ring
  zero_mul a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact zero_mul a1
    · change 0 * a2 + 0 * a1 = 0; ring
  mul_zero a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_zero a1
    · change a1 * 0 + a2 * 0 = 0; ring
  mul_comm a b := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_comm a1 b1
    · change a1 * b2 + a2 * b1 = b1 * a2 + b2 * a1; ring
  nsmul_zero a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  nsmul_succ n a := by cases a; rw [DualPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  zsmul_succ' n a := by cases a; rw [DualPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_neg' n a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · change Int.negSucc n • a1 = -((n + 1 : ℕ) • a1); exact negSucc_zsmul a1 n
    · change Int.negSucc n • a2 = -((n + 1 : ℕ) • a2); exact negSucc_zsmul a2 n
  natCast_zero := by rw [DualPS.ext_iff]; exact ⟨Nat.cast_zero, rfl⟩
  natCast_succ n := by rw [DualPS.ext_iff]; exact ⟨Nat.cast_succ n, (add_zero 0).symm⟩
  intCast_ofNat n := by rw [DualPS.ext_iff]; exact ⟨Int.cast_natCast n, rfl⟩
  intCast_negSucc n := by rw [DualPS.ext_iff]; exact ⟨Int.cast_negSucc n, (neg_zero).symm⟩

noncomputable def dualOf : PowerSeries ℤ →+* DualPS where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by rw [DualPS.ext_iff]; exact ⟨rfl, by change (0 : PowerSeries ℤ) = p * 0 + 0 * q; ring⟩
  map_zero' := rfl
  map_add' p q := by rw [DualPS.ext_iff]; exact ⟨rfl, (add_zero 0).symm⟩

lemma dualPS_val_mul (x y : DualPS) : (x * y).val = x.val * y.val := rfl
lemma dualPS_deriv_mul (x y : DualPS) : (x * y).deriv = x.val * y.deriv + x.deriv * y.val := rfl
lemma dualPS_val_add (x y : DualPS) : (x + y).val = x.val + y.val := rfl
lemma dualPS_deriv_add (x y : DualPS) : (x + y).deriv = x.deriv + y.deriv := rfl

lemma dualPS_val_prod {α : Type*} (s : Finset α) (f : α → DualPS) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, dualPS_val_mul, ih]

lemma dualPS_deriv_sum {α : Type*} (s : Finset α) (f : α → DualPS) :
    (∑ i ∈ s, f i).deriv = ∑ i ∈ s, (f i).deriv := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dualPS_deriv_add, ih]

lemma dualPS_pow_neg_one_pos (m : ℕ) :
    (⟨(-1 : PowerSeries ℤ), 1⟩ : DualPS) ^ m =
      ⟨(-1 : PowerSeries ℤ) ^ m, -(m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ m⟩ := by
  induction m with
  | zero =>
    rw [DualPS.ext_iff]
    exact ⟨(pow_zero _).symm, by change (0 : PowerSeries ℤ) = -((0 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ 0; simp⟩
  | succ k ih =>
    rw [pow_succ, ih, DualPS.ext_iff]
    constructor
    · change (-1 : PowerSeries ℤ) ^ k * (-1) = (-1) ^ (k + 1); rw [pow_succ]
    · change (-1 : PowerSeries ℤ) ^ k * 1 + -(k : PowerSeries ℤ) * (-1) ^ k * (-1) =
        -((k + 1 : ℕ) : PowerSeries ℤ) * (-1) ^ (k + 1)
      push_cast; rw [pow_succ]; ring

lemma dualPS_pow_neg_one_neg (m : ℕ) :
    (⟨(-1 : PowerSeries ℤ), -1⟩ : DualPS) ^ m =
      ⟨(-1 : PowerSeries ℤ) ^ m, (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ m⟩ := by
  induction m with
  | zero =>
    rw [DualPS.ext_iff]
    exact ⟨(pow_zero _).symm, by change (0 : PowerSeries ℤ) = ((0 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ 0; simp⟩
  | succ k ih =>
    rw [pow_succ, ih, DualPS.ext_iff]
    constructor
    · change (-1 : PowerSeries ℤ) ^ k * (-1) = (-1) ^ (k + 1); rw [pow_succ]
    · change (-1 : PowerSeries ℤ) ^ k * (-1) + (k : PowerSeries ℤ) * (-1) ^ k * (-1) =
        ((k + 1 : ℕ) : PowerSeries ℤ) * (-1) ^ (k + 1)
      push_cast; rw [pow_succ]; ring

lemma fk1_cube_eq_jacobiCube : fk 1 ^ 3 = jacobiCube := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  norm_num
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 2) (fk_coeff_zero 2)
  ext d
  let N := 2 * d + 2
  let z : DualPS := ⟨-1, 1⟩
  let zInv : DualPS := ⟨-1, -1⟩
  have hz : z * zInv = 1 := by
    rw [DualPS.ext_iff]; constructor
    · change (-1 : PowerSeries ℤ) * (-1) = 1; ring
    · change (-1 : PowerSeries ℤ) * (-1) + 1 * (-1) = 0; ring
  have hjtp := finite_jtp_shift_ring dualOf (a := 1) (b := 1) (by omega) (by omega) z zInv hz N
  have hderiv := congr_arg DualPS.deriv hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hderiv
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- Evaluate LHS deriv: equals -(fkTrunc 2 N * fkTrunc 2 (N - 1))
  have hlhs_deriv : (∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv =
      -(fkTrunc 2 N * fkTrunc 2 (N - 1)) := by
    rw [Finset.prod_mul_distrib]
    have hsplit : Finset.Icc 1 N = insert 1 ((Finset.Icc 1 (N - 1)).image (· + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · left; rfl
        · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (N - 1)).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      intro m hm; omega
    have hbase : (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * 1 - 1) - 1))) = ⟨0, -1⟩ := by
      rw [DualPS.ext_iff]; constructor
      · change (1 : PowerSeries ℤ) + (-1) * (PowerSeries.X ^ 0) = 0; simp
      · change (0 : PowerSeries ℤ) + ((-1) * 0 + (-1) * (PowerSeries.X ^ 0)) = -1; simp
    conv_lhs => arg 1; arg 2; rw [hsplit, Finset.prod_insert hnot]
    set P1 : DualPS := ∏ n ∈ Finset.Icc 1 N,
      (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1)))
    set P2 : DualPS := ∏ n ∈ (Finset.Icc 1 (N - 1)).image (· + 1),
      (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))
    rw [hbase, show P1 * (⟨0, -1⟩ * P2) = ⟨0, -1⟩ * (P1 * P2) by ring, dualPS_deriv_mul]
    have hzero : (⟨0, -1⟩ : DualPS).val = 0 := rfl
    have hneg1 : (⟨0, -1⟩ : DualPS).deriv = -1 := rfl
    rw [hzero, hneg1, zero_mul, zero_add, dualPS_val_mul, neg_one_mul]
    congr 1
    have hP1 : P1.val = fkTrunc 2 N := by
      dsimp only [P1]; rw [dualPS_val_prod]; unfold fkTrunc
      refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      change (1 : PowerSeries ℤ) + (-1) * PowerSeries.X ^ (1 * (2 * n - 1) + 1) = 1 - PowerSeries.X ^ (2 * n)
      rw [show 1 * (2 * n - 1) + 1 = 2 * n by omega]; ring
    have hP2 : P2.val = fkTrunc 2 (N - 1) := by
      dsimp only [P2]; rw [dualPS_val_prod, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
      unfold fkTrunc
      refine Finset.prod_congr rfl fun m _ => ?_
      change (1 : PowerSeries ℤ) + (-1) * PowerSeries.X ^ (1 * (2 * (m + 1) - 1) - 1) = 1 - PowerSeries.X ^ (2 * m)
      rw [show 1 * (2 * (m + 1) - 1) - 1 = 2 * m by omega]; ring
    rw [hP1, hP2]
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv * (fk 2 ^ 2)).coeff d =
      -(fk 2 * fk 2 ^ 3).coeff d := by
    rw [hlhs_deriv, neg_mul, map_neg]
    congr 1
    have hstep1 : ∀ j ≤ d, (fkTrunc 2 N * fkTrunc 2 (N - 1)).coeff j = (fk 2 * fk 2).coeff j :=
      coeff_mul_congr (fun i hi => (fk_coeff_eq_trunc (by omega) (by omega)).symm)
        (fun i hi => (fk_coeff_eq_trunc (by omega) (by omega)).symm)
    rw [coeff_mul_congr (d := d) hstep1 (fun _ _ => rfl) d (le_refl d)]
    congr 1; ring
  -- Evaluate RHS deriv * fk 2 ^ 2 at coeff d: equals -(fk 2 * substPow 2 jacobiCube).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2)).coeff d =
      -(fk 2 * substPow 2 jacobiCube).coeff d := by
    rw [dualPS_deriv_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        (((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2)).coeff d =
        (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
          ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      rw [dualPS_deriv_mul]
      change (((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).val * 0 +
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d = _
      simp only [mul_zero, zero_add, one_mul]
      by_cases hsmall : N - (d + 1) ≤ r ∧ r ≤ N + d
      · rw [ite_eq_left hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
      · rw [ite_eq_right hsmall]
        rw [show (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) ((r : ℤ) - N); simpa using this
        have hgt : (d : ℤ) < ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          rcases not_and_or.mp hsmall with h1 | h2
          · have : (r : ℤ) - N ≤ -(d : ℤ) - 2 := by omega
            nlinarith
          · have : (d : ℤ) + 1 ≤ (r : ℤ) - N := by omega
            nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
            ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - (d + 1)) (N + d),
          ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - (d + 1)) (N + d) =
        (Finset.range (d + 1)).image (fun k => N + k) ∪ (Finset.range (d + 1)).image (fun k => N - 1 - k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        by_cases h : N ≤ r
        · left; exact ⟨r - N, by omega, by omega⟩
        · right; exact ⟨N - 1 - r, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (d + 1)).image (fun k => N + k))
        ((Finset.range (d + 1)).image (fun k => N - 1 - k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1
      obtain ⟨b, _, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_union hdisj,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp at hxy; omega),
      ← Finset.sum_add_distrib]
    have hpair_term : ∀ k ∈ Finset.range (d + 1),
        ((if N ≤ N + k then z ^ (N + k - N) else zInv ^ (N - (N + k))).deriv *
          PowerSeries.X ^ ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d +
        ((if N ≤ N - 1 - k then z ^ (N - 1 - k - N) else zInv ^ (N - (N - 1 - k))).deriv *
          PowerSeries.X ^ ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        -(((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) *
          PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have heq1 : ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
        rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
        zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
      have heq2 : ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
        have hcast : ((N - 1 - k : ℕ) : ℤ) - (N : ℤ) = -((k : ℤ) + 1) := by omega
        have hnn : 0 ≤ (((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) (((N - 1 - k : ℕ) : ℤ) - N); simpa using this
        zify; rw [Int.toNat_of_nonneg hnn, hcast]; push_cast; ring
      rw [ite_eq_left (by omega), ite_eq_right (by omega),
        show N + k - N = k by omega, show N - (N - 1 - k) = k + 1 by omega,
        heq1, heq2, dualPS_pow_neg_one_pos k, dualPS_pow_neg_one_neg (k + 1)]
      dsimp only
      rw [← map_add, ← map_neg]
      congr 1
      push_cast; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hpair_term, Finset.sum_neg_distrib]
    congr 1
    rw [mul_comm (fk 2)]
    have hjac : (substPow 2 jacobiCube * fk 2).coeff d =
        ((∑ k ∈ Finset.range (d + 1),
          ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1)))) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      rw [substPow_coeff, map_sum]
      by_cases h2 : 2 ∣ j
      · rw [ite_eq_left h2]
        obtain ⟨m, rfl⟩ := h2
        unfold jacobiCube
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
            PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have htri : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          have hiff : k * (k + 1) / 2 = m ↔ 2 * m = k * (k + 1) := by
            obtain ⟨t, ht⟩ := htri; omega
          by_cases h : k * (k + 1) / 2 = m
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h), mul_one]
          · rw [ite_eq_right h, ite_eq_right (fun hc => h (hiff.mpr hc)), mul_zero]
        · intro k hk hnot
          simp only [Finset.mem_range] at hk hnot
          rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
            PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have hgt : 2 * m < k * (k + 1) := by nlinarith
          simp [show 2 * m ≠ k * (k + 1) by omega]
      · rw [ite_eq_right h2]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
          PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have htri : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
        have hne : j ≠ k * (k + 1) := fun h => h2 (h ▸ htri)
        simp [hne]
    rw [hjac, Finset.sum_mul, map_sum]
  have hneg : -(fk 2 * fk 2 ^ 3).coeff d = -(fk 2 * substPow 2 jacobiCube).coeff d := by
    rw [← hlhs, hcoeff, hrhs]
  omega


-- ========== Part 5 ==========



def intIcc (B : ℕ) : Finset ℤ :=
  (Finset.range (2 * B + 1)).image (fun i : ℕ => (i : ℤ) - (B : ℤ))

lemma mem_intIcc {B : ℕ} {x : ℤ} : x ∈ intIcc B ↔ -(B : ℤ) ≤ x ∧ x ≤ (B : ℤ) := by
  unfold intIcc
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨(x + (B : ℤ)).toNat, by omega, by omega⟩



-- ========== Part 6 ==========


/-! Part 4: Mod-27 Congruence and Proof of the main congruence -/

def psMod (m : ℤ) (p q : PowerSeries ℤ) : Prop :=
  ∀ d : ℕ, m ∣ (p.coeff d - q.coeff d)

lemma psMod_refl (m : ℤ) (p : PowerSeries ℤ) : psMod m p p := fun d => by simp

lemma psMod_symm {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) : psMod m q p := fun d => by
  have := (h d).neg_right
  rwa [neg_sub] at this

lemma psMod_trans {m : ℤ} {p q r : PowerSeries ℤ} (h1 : psMod m p q) (h2 : psMod m q r) :
    psMod m p r := fun d => by
  have := dvd_add (h1 d) (h2 d)
  rwa [sub_add_sub_cancel] at this

lemma psMod_of_dvd {m₁ m₂ : ℤ} (hd : m₁ ∣ m₂) {p q : PowerSeries ℤ} (h : psMod m₂ p q) :
    psMod m₁ p q := fun d => dvd_trans hd (h d)

lemma psMod_add {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ + q₁) (p₂ + q₂) := fun d => by
  rw [map_add, map_add, show p₁.coeff d + q₁.coeff d - (p₂.coeff d + q₂.coeff d) =
    (p₁.coeff d - p₂.coeff d) + (q₁.coeff d - q₂.coeff d) by ring]
  exact dvd_add (h1 d) (h2 d)

lemma psMod_sub {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ - q₁) (p₂ - q₂) := fun d => by
  rw [map_sub, map_sub, show p₁.coeff d - q₁.coeff d - (p₂.coeff d - q₂.coeff d) =
    (p₁.coeff d - p₂.coeff d) - (q₁.coeff d - q₂.coeff d) by ring]
  exact dvd_sub (h1 d) (h2 d)

lemma psMod_mul {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ * q₁) (p₂ * q₂) := fun d => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun xy _ => ?_
  rw [show p₁.coeff xy.1 * q₁.coeff xy.2 - p₂.coeff xy.1 * q₂.coeff xy.2 =
    (p₁.coeff xy.1 - p₂.coeff xy.1) * q₁.coeff xy.2 + p₂.coeff xy.1 * (q₁.coeff xy.2 - q₂.coeff xy.2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (h1 xy.1) _) (dvd_mul_of_dvd_right (h2 xy.2) _)

lemma psMod_mul_left {m : ℤ} (r : PowerSeries ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (r * p) (r * q) := psMod_mul (psMod_refl m r) h

lemma psMod_mul_right {m : ℤ} (r : PowerSeries ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (p * r) (q * r) := psMod_mul h (psMod_refl m r)

lemma psMod_pow {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) (n : ℕ) :
    psMod m (p ^ n) (q ^ n) := by
  induction n with
  | zero => simp [psMod_refl]
  | succ k ih => rw [pow_succ, pow_succ]; exact psMod_mul ih h

lemma psMod_C_mul {m : ℤ} (c : ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod (c * m) ((c : PowerSeries ℤ) * p) ((c : PowerSeries ℤ) * q) := fun d => by
  rw [show ((c : PowerSeries ℤ) * p).coeff d = c * p.coeff d by
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]]
  rw [show ((c : PowerSeries ℤ) * q).coeff d = c * q.coeff d by
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]]
  rw [← mul_sub]
  exact mul_dvd_mul_left c (h d)

lemma psMod_add_mul_zero (m : ℤ) (p r : PowerSeries ℤ) :
    psMod m (p + (m : PowerSeries ℤ) * r) p := fun d => by
  rw [map_add, show ((m : PowerSeries ℤ) * r).coeff d = m * r.coeff d by
    rw [show (m : PowerSeries ℤ) = PowerSeries.C m by simp, PowerSeries.coeff_C_mul],
    add_sub_cancel_left]
  exact dvd_mul_right m _

lemma psMod_substPow {m : ℤ} {p q : PowerSeries ℤ} (k : ℕ) (h : psMod m p q) :
    psMod m (substPow k p) (substPow k q) := fun d => by
  rw [substPow_coeff, substPow_coeff]
  by_cases hd : k ∣ d
  · rw [ite_eq_left hd, ite_eq_left hd]; exact h (d / k)
  · rw [ite_eq_right hd, ite_eq_right hd]; simp

lemma psMod_exists_sub {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) :
    ∃ r : PowerSeries ℤ, p = q + (m : PowerSeries ℤ) * r := by
  refine ⟨PowerSeries.mk fun d => (p.coeff d - q.coeff d) / m, ?_⟩
  ext d
  rw [map_add, show ((m : PowerSeries ℤ) * PowerSeries.mk (fun d => (p.coeff d - q.coeff d) / m)).coeff d =
    m * ((p.coeff d - q.coeff d) / m) by
    rw [show (m : PowerSeries ℤ) = PowerSeries.C m by simp, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]]
  obtain ⟨t, ht⟩ := h d
  by_cases hm : m = 0
  · subst hm; simp at ht; omega
  · rw [ht, Int.mul_ediv_cancel_left t hm]; omega

lemma psMod_cube_of_mod3 {a b : PowerSeries ℤ} (h : psMod 3 a b) :
    psMod 9 (a ^ 3) (b ^ 3) := by
  obtain ⟨r, rfl⟩ := psMod_exists_sub h
  have heq : (b + (3 : PowerSeries ℤ) * r) ^ 3 =
      b ^ 3 + (9 : PowerSeries ℤ) * (b ^ 2 * r + 3 * b * r ^ 2 + 3 * r ^ 3) := by ring
  push_cast; rw [heq]; exact psMod_add_mul_zero 9 _ _

lemma psMod_cube_inv27 {a b : PowerSeries ℤ} (h : psMod 3 a b) :
    psMod 27 (a ^ 3 * (4 * b - 3 * a)) (b ^ 4) := by
  obtain ⟨r, rfl⟩ := psMod_exists_sub h
  have heq : (b + (3 : PowerSeries ℤ) * r) ^ 3 * (4 * b - 3 * (b + (3 : PowerSeries ℤ) * r)) =
      b ^ 4 + (27 : PowerSeries ℤ) * (-2 * b ^ 2 * r ^ 2 - 8 * b * r ^ 3 - 9 * r ^ 4) := by ring
  push_cast; rw [heq]; exact psMod_add_mul_zero 27 _ _

lemma psMod_cancel_of_coeff_zero_eq_one {m : ℤ} {u p q : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : psMod m (p * u) (q * u)) : psMod m p q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd := h d
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib] at hd
    have hmem : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
    rw [← Finset.add_sum_erase _ _ hmem] at hd
    have hrest : m ∣ ∑ xy ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
        (p.coeff xy.1 * u.coeff xy.2 - q.coeff xy.1 * u.coeff xy.2) := by
      refine Finset.dvd_sum fun xy hxy => ?_
      have hne : xy ≠ (d, 0) := (Finset.mem_erase.mp hxy).1
      have hsum : xy.1 + xy.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hxy).2
      have hlt : xy.1 < d := by
        by_contra hge
        have h1 : xy.1 = d := by omega
        have h2 : xy.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (ih xy.1 hlt) _
    have hlead := (dvd_add_left hrest).mp hd
    rw [hu, mul_one, mul_one] at hlead
    exact hlead

lemma psMod_fk_cube {k : ℕ} (hk : 1 ≤ k) : psMod 3 (fk k ^ 3) (fk (3 * k)) := by
  have htrunc : ∀ N : ℕ, psMod 3 (fkTrunc k N ^ 3) (fkTrunc (3 * k) N) := by
    intro N
    induction N with
    | zero => unfold fkTrunc; simp [psMod_refl]
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      unfold fkTrunc at ih ⊢
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot, mul_pow]
      refine psMod_mul ?_ ih
      have hfac : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 3 =
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * k * (m + 1))) +
          (3 : PowerSeries ℤ) * ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (k * (m + 1))) -
            (PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) := by
        have h3 : (PowerSeries.X : PowerSeries ℤ) ^ (3 * k * (m + 1)) =
            ((PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 3 := by
          rw [← pow_mul]; congr 1; ring
        have h2 : (PowerSeries.X : PowerSeries ℤ) ^ (2 * (k * (m + 1))) =
            ((PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
        rw [h3, h2]; ring
      rw [hfac]
      exact psMod_add_mul_zero 3 _ _
  intro d
  have h1 : (fk k ^ 3).coeff d = (fkTrunc k d ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    have hA := coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d))
      (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d))
    exact coeff_mul_congr (d := d) hA (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d)) d (le_refl d)
  have h2 : (fk (3 * k)).coeff d = (fkTrunc (3 * k) d).coeff d :=
    fk_coeff_eq_trunc (by omega) (le_refl d)
  rw [h1, h2]
  exact htrunc d d

/-! 3-Dissection Operator `extract3` -/

noncomputable def extract3 (r : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => p.coeff (3 * m + r)

lemma extract3_coeff (r : ℕ) (p : PowerSeries ℤ) (m : ℕ) :
    (extract3 r p).coeff m = p.coeff (3 * m + r) := by
  unfold extract3; rw [PowerSeries.coeff_mk]

lemma extract3_add (r : ℕ) (p q : PowerSeries ℤ) :
    extract3 r (p + q) = extract3 r p + extract3 r q := by
  ext m; simp [extract3_coeff]

lemma extract3_sub (r : ℕ) (p q : PowerSeries ℤ) :
    extract3 r (p - q) = extract3 r p - extract3 r q := by
  ext m; simp [extract3_coeff]

lemma extract3_psMod {m : ℤ} {r : ℕ} {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (extract3 r p) (extract3 r q) := fun d => by
  rw [extract3_coeff, extract3_coeff]; exact h (3 * d + r)

lemma extract3_mul_substPow3 {r : ℕ} (hr : r < 3) (p q : PowerSeries ℤ) :
    extract3 r (p * substPow 3 q) = extract3 r p * q := by
  ext m
  rw [extract3_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ → ℕ × ℕ := fun xy => (3 * xy.1 + r, 3 * xy.2)
  have hsub : (Finset.HasAntidiagonal.antidiagonal m).image emb ⊆
      Finset.HasAntidiagonal.antidiagonal (3 * m + r) := by
    intro uv huv
    simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, emb] at huv ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := huv; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (by
      intro x _ y _ hxy; simp only [emb, Prod.mk.injEq] at hxy
      ext <;> omega)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [emb, extract3_coeff, substPow_coeff_mul (by omega : 0 < 3)]
  · intro uv huv hnot
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [substPow_coeff]
    by_cases h3 : 3 ∣ uv.2
    · exfalso; apply hnot
      obtain ⟨b, hb⟩ := h3
      simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, emb]
      refine ⟨(m - b, b), by omega, ?_⟩
      ext <;> dsimp only <;> omega
    · rw [ite_eq_right h3, mul_zero]

lemma extract3_0_substPow3 (p : PowerSeries ℤ) : extract3 0 (substPow 3 p) = p := by
  ext m; rw [extract3_coeff, add_zero, substPow_coeff_mul (by omega)]

lemma extract3_2_substPow3 (p : PowerSeries ℤ) : extract3 2 (substPow 3 p) = 0 := by
  ext m; rw [extract3_coeff, substPow_coeff, map_zero]
  rw [ite_eq_right (by omega : ¬ 3 ∣ (3 * m + 2))]

lemma extract3_2_X_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X * substPow 3 p) = 0 := by
  ext m
  rw [extract3_coeff, map_zero, show (PowerSeries.X : PowerSeries ℤ) * substPow 3 p =
    substPow 3 p * PowerSeries.X ^ 1 by ring, PowerSeries.coeff_mul_X_pow']
  rw [ite_eq_left (by omega : 1 ≤ 3 * m + 2), substPow_coeff, ite_eq_right (by omega : ¬ 3 ∣ (3 * m + 2 - 1))]

lemma extract3_2_X_sq_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 2 * substPow 3 p) = p := by
  ext m
  rw [extract3_coeff, mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega : 2 ≤ 3 * m + 2),
    show 3 * m + 2 - 2 = 3 * m by omega, substPow_coeff_mul (by omega)]

lemma extract3_2_X_cube_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 3 * substPow 3 p) = 0 := by
  have : PowerSeries.X ^ 3 * substPow 3 p = substPow 3 (PowerSeries.X * p) := by
    rw [substPow_mul (by omega), show PowerSeries.X = (PowerSeries.X : PowerSeries ℤ) ^ 1 by simp,
      substPow_X_pow (by omega) 1]; norm_num
  rw [this, extract3_2_substPow3]

/-! Exact 3-Dissections of `psi` and `jacobiCube` -/

lemma tri_mod_3_cases (k : ℕ) :
    (k % 3 = 0 → k * (k + 1) / 2 = 3 * ((k / 3) * (3 * (k / 3) + 1) / 2)) ∧
    (k % 3 = 2 → k * (k + 1) / 2 = 3 * (((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) / 2)) ∧
    (k % 3 = 1 → k * (k + 1) / 2 = 3 * (3 * ((k / 3) * (k / 3 + 1) / 2)) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    set j := k / 3
    have hk : k = 3 * j := by omega
    have hev : 2 ∣ j * (3 * j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (6 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by rw [ht]; ring⟩
    obtain ⟨t, ht⟩ := hev
    rw [hk, show 3 * j * (3 * j + 1) = 2 * (3 * t) by linarith [ht]]
    omega
  · intro h2
    set j := (k + 1) / 3
    have hj1 : 1 ≤ j := by omega
    have hk : k = 3 * j - 1 := by omega
    have hev : 2 ∣ j * (3 * j - 1) := two_dvd_mul_three_sub_one j hj1
    obtain ⟨t, ht⟩ := hev
    have hmul : k * (k + 1) = 3 * (j * (3 * j - 1)) := by
      rw [hk, show 3 * j - 1 + 1 = 3 * j by omega]; ring
    rw [hmul, ht]; omega
  · intro h1
    set j := k / 3
    have hk : k = 3 * j + 1 := by omega
    have hev : 2 ∣ j * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
    obtain ⟨t, ht⟩ := hev
    have hmul : k * (k + 1) = 2 * (9 * t + 1) := by
      rw [hk]; linarith [show (3 * j + 1) * (3 * j + 1 + 1) = 9 * (j * (j + 1)) + 2 by ring, ht]
    rw [hmul, show j * (j + 1) / 2 = t by omega]; omega

lemma psi_dissect : psi = substPow 3 psi0 + PowerSeries.X * substPow 9 psi := by
  ext d
  rw [map_add, substPow_coeff, mul_comm PowerSeries.X, show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp,
    PowerSeries.coeff_mul_X_pow']
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · -- d = 3 * m
    set m := d / 3
    have hd : d = 3 * m := by omega
    have h3d : 3 ∣ d := ⟨m, hd⟩
    rw [ite_eq_left h3d]
    have hX0 : (if 1 ≤ d then (substPow 9 psi).coeff (d - 1) else 0) = 0 := by
      by_cases hd1 : 1 ≤ d
      · rw [ite_eq_left hd1, substPow_coeff, ite_eq_right (by omega : ¬ 9 ∣ (d - 1))]
      · rw [ite_eq_right hd1]
    rw [hX0, add_zero]
    unfold psi psi0
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    -- Partition range (d+1) into k = 0, k = 3j (j=1..m), k = 3j-1 (j=1..m), and rest
    let S0 : Finset ℕ := insert 0 ((Finset.Icc 1 m).image (fun j => 3 * j) ∪ (Finset.Icc 1 m).image (fun j => 3 * j - 1))
    have hsub : S0 ⊆ Finset.range (d + 1) := by
      intro k hk
      simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      rcases hk with rfl | ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩ <;> omega
    rw [← Finset.sum_subset hsub]
    · have h0not : 0 ∉ (Finset.Icc 1 m).image (fun j => 3 * j) ∪ (Finset.Icc 1 m).image (fun j => 3 * j - 1) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
        constructor <;> intro j hj <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 m).image (fun j => 3 * j)) ((Finset.Icc 1 m).image (fun j => 3 * j - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1; obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2; omega
      rw [Finset.sum_insert h0not, Finset.sum_union hdisj,
        Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
      have hbase : (if 0 * (0 + 1) / 2 = d then (1 : ℤ) else 0) = if m = 0 then 1 else 0 := by
        by_cases hm : m = 0 <;> simp [hm, hd]
      have hs1 : ∑ j ∈ Finset.Icc 1 m, (if (3 * j) * (3 * j + 1) / 2 = d then (1 : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 m, (if j * (3 * j + 1) / 2 = m then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j)).1 (by omega)
        rw [show 3 * j / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (3 * j + 1) / 2 = m <;> simp [h]
      have hs2 : ∑ j ∈ Finset.Icc 1 m, (if (3 * j - 1) * (3 * j - 1 + 1) / 2 = d then (1 : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 m, (if j * (3 * j - 1) / 2 = m then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have htri := (tri_mod_3_cases (3 * j - 1)).2.1 (by omega)
        rw [show (3 * j - 1 + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (3 * j - 1) / 2 = m <;> simp [h]
      rw [hbase, hs1, hs2]; ring
    · intro k hk hnot
      by_cases heq : k * (k + 1) / 2 = d
      · exfalso; apply hnot
        simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rcases eq_or_ne k 0 with rfl | hk0
        · left; rfl
        · have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · right; left
            have htri := (tri_mod_3_cases k).1 hk0'
            refine ⟨k / 3, ⟨by omega, ?_⟩, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (3 * (k / 3) + 1) / 2 := by
              have hk3 : 1 ≤ k / 3 := by omega
              have : 2 * (k / 3) ≤ (k / 3) * (3 * (k / 3) + 1) := by nlinarith
              omega
            omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
          · right; right
            have htri := (tri_mod_3_cases k).2.1 hk2'
            refine ⟨(k + 1) / 3, ⟨by omega, ?_⟩, by omega⟩
            have hj1 : 1 ≤ (k + 1) / 3 := by omega
            have hle : (k + 1) / 3 ≤ ((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) / 2 := by
              have : 2 * ((k + 1) / 3) ≤ ((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) := by
                have h3 : 2 ≤ 3 * ((k + 1) / 3) - 1 := by omega
                nlinarith
              omega
            omega
      · rw [ite_eq_right heq]
  · -- d = 3 * m + 1
    rw [ite_eq_right (by omega : ¬ 3 ∣ d), zero_add, ite_eq_left (by omega : 1 ≤ d), substPow_coeff]
    by_cases h9 : 9 ∣ (d - 1)
    · rw [ite_eq_left h9]
      obtain ⟨r, hr⟩ := h9
      have hd : d = 9 * r + 1 := by omega
      rw [show (d - 1) / 9 = r by omega]
      unfold psi; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      let img := (Finset.range (r + 1)).image (fun j => 3 * j + 1)
      have hsub : img ⊆ Finset.range (d + 1) := by
        intro k hk; simp only [img, Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j + 1)).2.2 (by omega)
        rw [show (3 * j + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (j + 1) / 2 = r
        · rw [ite_eq_left (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right h]
      · intro k hk hnot
        by_cases heq : k * (k + 1) / 2 = d
        · exfalso; apply hnot
          simp only [img, Finset.mem_image, Finset.mem_range]
          have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · have htri := (tri_mod_3_cases k).1 hk0'; omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'
            refine ⟨k / 3, ?_, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (k / 3 + 1) / 2 := by
              rcases Nat.eq_zero_or_pos (k / 3) with h0 | hpos
              · simp [h0]
              · have : 2 * (k / 3) ≤ (k / 3) * (k / 3 + 1) := by nlinarith
                omega
            omega
          · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
        · rw [ite_eq_right heq]
    · rw [ite_eq_right h9]
      unfold psi; rw [PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * (k + 1) / 2 ≠ d := by
        intro heq
        have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkm with hk0' | hk1' | hk2'
        · have htri := (tri_mod_3_cases k).1 hk0'; omega
        · have htri := (tri_mod_3_cases k).2.2 hk1'
          apply h9; exact ⟨(k / 3) * (k / 3 + 1) / 2, by omega⟩
        · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
      rw [ite_eq_right hne]
  · -- d = 3 * m + 2
    rw [ite_eq_right (by omega : ¬ 3 ∣ d), zero_add, ite_eq_left (by omega : 1 ≤ d),
      substPow_coeff, ite_eq_right (by omega : ¬ 9 ∣ (d - 1))]
    unfold psi; rw [PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k * (k + 1) / 2 ≠ d := by
      intro heq
      have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hkm with hk0' | hk1' | hk2'
      · have htri := (tri_mod_3_cases k).1 hk0'; omega
      · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
      · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
    rw [ite_eq_right hne]

lemma jacobiCube_dissect :
    jacobiCube = substPow 3 (extract3 0 jacobiCube) - 3 * PowerSeries.X * substPow 9 jacobiCube := by
  ext d
  rw [map_sub, substPow_coeff, show (3 : PowerSeries ℤ) * PowerSeries.X * substPow 9 jacobiCube =
    PowerSeries.C (3 : ℤ) * (substPow 9 jacobiCube * PowerSeries.X ^ 1) by simp; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3d : 3 ∣ d := ⟨d / 3, by omega⟩
    rw [ite_eq_left h3d, extract3_coeff, add_zero, show 3 * (d / 3) = d by omega]
    have hX0 : (if 1 ≤ d then (substPow 9 jacobiCube).coeff (d - 1) else 0) = 0 := by
      by_cases hd1 : 1 ≤ d
      · rw [ite_eq_left hd1, substPow_coeff, ite_eq_right (by omega : ¬ 9 ∣ (d - 1))]
      · rw [ite_eq_right hd1]
    rw [hX0, mul_zero, sub_zero]
  · rw [ite_eq_right (by omega : ¬ 3 ∣ d), zero_sub, ite_eq_left (by omega : 1 ≤ d), substPow_coeff]
    by_cases h9 : 9 ∣ (d - 1)
    · rw [ite_eq_left h9]
      obtain ⟨r, hr⟩ := h9
      have hd : d = 9 * r + 1 := by omega
      rw [show (d - 1) / 9 = r by omega]
      unfold jacobiCube; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum, ← Finset.sum_neg_distrib]
      let img := (Finset.range (r + 1)).image (fun j => 3 * j + 1)
      have hsub : img ⊆ Finset.range (d + 1) := by
        intro k hk; simp only [img, Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j + 1)).2.2 (by omega)
        rw [show (3 * j + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        have hsign : (-1 : ℤ) ^ (3 * j + 1) = -((-1 : ℤ) ^ j) := by
          rw [pow_succ, show 3 * j = j + 2 * j by omega, pow_add, pow_mul]
          norm_num
        by_cases h : j * (j + 1) / 2 = r
        · rw [ite_eq_left (by omega), ite_eq_left h, hsign]; push_cast; ring
        · rw [ite_eq_right (by omega), ite_eq_right h]; ring
      · intro k hk hnot
        by_cases heq : k * (k + 1) / 2 = d
        · exfalso; apply hnot
          simp only [img, Finset.mem_image, Finset.mem_range]
          have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · have htri := (tri_mod_3_cases k).1 hk0'; omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'
            refine ⟨k / 3, ?_, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (k / 3 + 1) / 2 := by
              rcases Nat.eq_zero_or_pos (k / 3) with h0 | hpos
              · simp [h0]
              · have : 2 * (k / 3) ≤ (k / 3) * (k / 3 + 1) := by nlinarith
                omega
            omega
          · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
        · rw [ite_eq_right heq]
    · rw [ite_eq_right h9, mul_zero, neg_zero]
      unfold jacobiCube; rw [PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * (k + 1) / 2 ≠ d := by
        intro heq
        have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkm with hk0' | hk1' | hk2'
        · have htri := (tri_mod_3_cases k).1 hk0'; omega
        · have htri := (tri_mod_3_cases k).2.2 hk1'
          apply h9; exact ⟨(k / 3) * (k / 3 + 1) / 2, by omega⟩
        · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
      rw [ite_eq_right hne]
  · rw [ite_eq_right (by omega : ¬ 3 ∣ d), zero_sub, ite_eq_left (by omega : 1 ≤ d),
      substPow_coeff, ite_eq_right (by omega : ¬ 9 ∣ (d - 1)), mul_zero, neg_zero]
    unfold jacobiCube; rw [PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k * (k + 1) / 2 ≠ d := by
      intro heq
      have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hkm with hk0' | hk1' | hk2'
      · have htri := (tri_mod_3_cases k).1 hk0'; omega
      · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
      · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
    rw [ite_eq_right hne]




/-- Eisenstein integer extension of `PowerSeries ℤ`: `re + im * ω` with `ω ^ 2 = -1 - ω`. -/
structure EisenPS where
  re : PowerSeries ℤ
  im : PowerSeries ℤ

lemma EisenPS.ext_iff (x y : EisenPS) : x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp

noncomputable instance instCommRingEisenPS : CommRing EisenPS where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  mul x y := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by cases a; cases b; cases c; rw [EisenPS.ext_iff]; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by cases a; rw [EisenPS.ext_iff]; exact ⟨zero_add _, zero_add _⟩
  add_zero a := by cases a; rw [EisenPS.ext_iff]; exact ⟨add_zero _, add_zero _⟩
  add_comm a b := by cases a; cases b; rw [EisenPS.ext_iff]; exact ⟨add_comm _ _, add_comm _ _⟩
  neg_add_cancel a := by cases a; rw [EisenPS.ext_iff]; exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg a b := by cases a; cases b; rw [EisenPS.ext_iff]; exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  mul_assoc a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [EisenPS.ext_iff]; constructor
    · change (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
        a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1 - b2 * c2); ring
    · change (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1 - a2 * b2) * c2 =
        a1 * (b1 * c2 + b2 * c1 - b2 * c2) + a2 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1 - b2 * c2); ring
  one_mul a := by
    cases a with | mk a1 a2 =>
    rw [EisenPS.ext_iff]; constructor
    · change 1 * a1 - 0 * a2 = a1; ring
    · change 1 * a2 + 0 * a1 - 0 * a2 = a2; ring
  mul_one a := by
    cases a with | mk a1 a2 =>
    rw [EisenPS.ext_iff]; constructor
    · change a1 * 1 - a2 * 0 = a1; ring
    · change a1 * 0 + a2 * 1 - a2 * 0 = a2; ring
  left_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [EisenPS.ext_iff]; constructor
    · change a1 * (b1 + c1) - a2 * (b2 + c2) = (a1 * b1 - a2 * b2) + (a1 * c1 - a2 * c2); ring
    · change a1 * (b2 + c2) + a2 * (b1 + c1) - a2 * (b2 + c2) =
        (a1 * b2 + a2 * b1 - a2 * b2) + (a1 * c2 + a2 * c1 - a2 * c2); ring
  right_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [EisenPS.ext_iff]; constructor
    · change (a1 + b1) * c1 - (a2 + b2) * c2 = (a1 * c1 - a2 * c2) + (b1 * c1 - b2 * c2); ring
    · change (a1 + b1) * c2 + (a2 + b2) * c1 - (a2 + b2) * c2 =
        (a1 * c2 + a2 * c1 - a2 * c2) + (b1 * c2 + b2 * c1 - b2 * c2); ring
  zero_mul a := by
    cases a with | mk a1 a2 =>
    rw [EisenPS.ext_iff]; constructor
    · change 0 * a1 - 0 * a2 = 0; ring
    · change 0 * a2 + 0 * a1 - 0 * a2 = 0; ring
  mul_zero a := by
    cases a with | mk a1 a2 =>
    rw [EisenPS.ext_iff]; constructor
    · change a1 * 0 - a2 * 0 = 0; ring
    · change a1 * 0 + a2 * 0 - a2 * 0 = 0; ring
  mul_comm a b := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    rw [EisenPS.ext_iff]; constructor
    · change a1 * b1 - a2 * b2 = b1 * a1 - b2 * a2; ring
    · change a1 * b2 + a2 * b1 - a2 * b2 = b1 * a2 + b2 * a1 - b2 * a2; ring
  nsmul_zero a := by cases a; rw [EisenPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  nsmul_succ n a := by cases a; rw [EisenPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' a := by cases a; rw [EisenPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  zsmul_succ' n a := by cases a; rw [EisenPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_neg' n a := by
    cases a with | mk a1 a2 =>
    rw [EisenPS.ext_iff]; constructor
    · change Int.negSucc n • a1 = -((n + 1 : ℕ) • a1); exact negSucc_zsmul a1 n
    · change Int.negSucc n • a2 = -((n + 1 : ℕ) • a2); exact negSucc_zsmul a2 n
  natCast_zero := by rw [EisenPS.ext_iff]; exact ⟨Nat.cast_zero, rfl⟩
  natCast_succ n := by rw [EisenPS.ext_iff]; exact ⟨Nat.cast_succ n, (add_zero 0).symm⟩
  intCast_ofNat n := by rw [EisenPS.ext_iff]; exact ⟨Int.cast_natCast n, rfl⟩
  intCast_negSucc n := by rw [EisenPS.ext_iff]; exact ⟨Int.cast_negSucc n, (neg_zero).symm⟩

lemma eisen_re_add (x y : EisenPS) : (x + y).re = x.re + y.re := rfl
lemma eisen_im_add (x y : EisenPS) : (x + y).im = x.im + y.im := rfl
lemma eisen_re_sub (x y : EisenPS) : (x - y).re = x.re - y.re := rfl
lemma eisen_im_sub (x y : EisenPS) : (x - y).im = x.im - y.im := rfl
lemma eisen_re_neg (x : EisenPS) : (-x).re = -x.re := rfl
lemma eisen_im_neg (x : EisenPS) : (-x).im = -x.im := rfl
lemma eisen_re_mul (x y : EisenPS) : (x * y).re = x.re * y.re - x.im * y.im := rfl
lemma eisen_im_mul (x y : EisenPS) : (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

noncomputable def eisenEmbed : PowerSeries ℤ →+* EisenPS where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by rw [EisenPS.ext_iff]; constructor <;> [change p * q = p * q - 0 * 0; change (0 : PowerSeries ℤ) = p * 0 + 0 * q - 0 * 0] <;> ring
  map_zero' := rfl
  map_add' p q := by rw [EisenPS.ext_iff]; exact ⟨rfl, (add_zero 0).symm⟩

noncomputable def omegaPS : EisenPS := ⟨0, 1⟩

lemma omegaPS_sq : omegaPS ^ 2 = -1 - omegaPS := by
  rw [sq, EisenPS.ext_iff]; constructor
  · change (0 : PowerSeries ℤ) * 0 - 1 * 1 = -(1 : PowerSeries ℤ) - 0; ring
  · change (0 : PowerSeries ℤ) * 1 + 1 * 0 - 1 * 1 = -(0 : PowerSeries ℤ) - 1; ring

lemma omegaPS_cube : omegaPS ^ 3 = 1 := by
  rw [pow_succ, omegaPS_sq, EisenPS.ext_iff]; constructor
  · change (-(1 : PowerSeries ℤ) - 0) * 0 - (-(0 : PowerSeries ℤ) - 1) * 1 = 1; ring
  · change (-(1 : PowerSeries ℤ) - 0) * 1 + (-(0 : PowerSeries ℤ) - 1) * 0 - (-(0 : PowerSeries ℤ) - 1) * 1 = 0; ring

lemma omegaPS_pow_mod3 (n : ℕ) : omegaPS ^ n = omegaPS ^ (n % 3) := by
  have h : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  conv_lhs => rw [h, pow_add, pow_mul, omegaPS_cube, one_pow, one_mul]

/-- Substitution `X ↦ ω * X` on `PowerSeries ℤ` into `EisenPS`. -/
noncomputable def substOmega (p : PowerSeries ℤ) : EisenPS :=
  ⟨PowerSeries.mk fun d => if d % 3 = 0 then p.coeff d else if d % 3 = 2 then -(p.coeff d) else 0,
   PowerSeries.mk fun d => if d % 3 = 1 then p.coeff d else if d % 3 = 2 then -(p.coeff d) else 0⟩

/-- Substitution `X ↦ ω ^ 2 * X` on `PowerSeries ℤ` into `EisenPS`. -/
noncomputable def substOmega2 (p : PowerSeries ℤ) : EisenPS :=
  ⟨PowerSeries.mk fun d => if d % 3 = 0 then p.coeff d else if d % 3 = 1 then -(p.coeff d) else 0,
   PowerSeries.mk fun d => if d % 3 = 2 then p.coeff d else if d % 3 = 1 then -(p.coeff d) else 0⟩

/-- Conjugate of `EisenPS`: `(x + y ω) ↦ (x - y) - y ω = x + y ω^2`. -/
noncomputable def eisenConj (z : EisenPS) : EisenPS := ⟨z.re - z.im, -z.im⟩

lemma eisenConj_substOmega (p : PowerSeries ℤ) : eisenConj (substOmega p) = substOmega2 p := by
  rw [EisenPS.ext_iff]; constructor
  · ext d; dsimp [eisenConj, substOmega, substOmega2]; simp only [map_sub, map_neg, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]
  · ext d; dsimp [eisenConj, substOmega, substOmega2]; simp only [map_sub, map_neg, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]

lemma eisenConj_mul (x y : EisenPS) : eisenConj (x * y) = eisenConj x * eisenConj y := by
  rw [EisenPS.ext_iff]; constructor
  · change (x.re * y.re - x.im * y.im) - (x.re * y.im + x.im * y.re - x.im * y.im) =
      (x.re - x.im) * (y.re - y.im) - (-x.im) * (-y.im); ring
  · change -(x.re * y.im + x.im * y.re - x.im * y.im) =
      (x.re - x.im) * (-y.im) + (-x.im) * (y.re - y.im) - (-x.im) * (-y.im); ring

lemma eisenConj_add (x y : EisenPS) : eisenConj (x + y) = eisenConj x + eisenConj y := by
  rw [EisenPS.ext_iff]; constructor
  · change (x.re + y.re) - (x.im + y.im) = (x.re - x.im) + (y.re - y.im); ring
  · change -(x.im + y.im) = -x.im + -y.im; ring

lemma eisenConj_sub (x y : EisenPS) : eisenConj (x - y) = eisenConj x - eisenConj y := by
  rw [EisenPS.ext_iff]; constructor
  · change (x.re - y.re) - (x.im - y.im) = (x.re - x.im) - (y.re - y.im); ring
  · change -(x.im - y.im) = -x.im - -y.im; ring

lemma eisenConj_one : eisenConj 1 = 1 := by
  rw [EisenPS.ext_iff]; constructor <;> [change (1 : PowerSeries ℤ) - 0 = 1; change -(0 : PowerSeries ℤ) = 0] <;> ring

lemma eisenConj_eisenEmbed (p : PowerSeries ℤ) : eisenConj (eisenEmbed p) = eisenEmbed p := by
  rw [EisenPS.ext_iff]; constructor <;> [change p - 0 = p; change -(0 : PowerSeries ℤ) = 0] <;> ring

lemma eisenConj_omegaPS : eisenConj omegaPS = omegaPS ^ 2 := by
  rw [omegaPS_sq, EisenPS.ext_iff]; constructor
  · change (0 : PowerSeries ℤ) - 1 = -(1 : PowerSeries ℤ) - 0; ring
  · change -(1 : PowerSeries ℤ) = -(0 : PowerSeries ℤ) - 1; ring

lemma substOmega_add (p q : PowerSeries ℤ) : substOmega (p + q) = substOmega p + substOmega q := by
  rw [EisenPS.ext_iff]; constructor
  · ext d; rw [eisen_re_add]; dsimp [substOmega]; simp only [map_add, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h] <;> ring
  · ext d; rw [eisen_im_add]; dsimp [substOmega]; simp only [map_add, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h] <;> ring

lemma substOmega_sub (p q : PowerSeries ℤ) : substOmega (p - q) = substOmega p - substOmega q := by
  rw [EisenPS.ext_iff]; constructor
  · ext d; rw [eisen_re_sub]; dsimp [substOmega]; simp only [map_sub, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h] <;> ring
  · ext d; rw [eisen_im_sub]; dsimp [substOmega]; simp only [map_sub, PowerSeries.coeff_mk]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h] <;> ring

lemma substOmega_one : substOmega 1 = 1 := by
  have h1re : (1 : EisenPS).re = 1 := rfl
  have h1im : (1 : EisenPS).im = 0 := rfl
  rw [EisenPS.ext_iff, h1re, h1im]; constructor
  · ext d; dsimp [substOmega]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hd : d = 0 <;> simp [hd]
  · ext d; dsimp [substOmega]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
    by_cases hd : d = 0 <;> simp [hd]

lemma substOmega_C (c : ℤ) : substOmega (PowerSeries.C c) = eisenEmbed (PowerSeries.C c) := by
  rw [EisenPS.ext_iff]; constructor <;> ext d <;> dsimp [substOmega, eisenEmbed] <;>
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C, map_zero] <;>
    (by_cases hd : d = 0 <;> simp [hd])

lemma substOmega_X_pow (r : ℕ) :
    substOmega ((PowerSeries.X : PowerSeries ℤ) ^ r) = omegaPS ^ r * eisenEmbed (PowerSeries.X ^ r) := by
  rw [omegaPS_pow_mod3]
  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod with hm | hm | hm <;> rw [hm]
  · rw [pow_zero, one_mul, EisenPS.ext_iff]; constructor
    · ext d; dsimp [substOmega, eisenEmbed]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
      by_cases hd : d = r <;> simp [hd, hm]
    · ext d; dsimp [substOmega, eisenEmbed]; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_zero]
      by_cases hd : d = r <;> simp [hd, hm]
  · rw [pow_one, EisenPS.ext_iff]; constructor <;> ext d
    · rw [eisen_re_mul]; dsimp [substOmega, eisenEmbed, omegaPS]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, zero_mul, mul_zero, sub_zero, map_zero]
      by_cases hd : d = r <;> simp [hd, hm]
    · rw [eisen_im_mul]; dsimp [substOmega, eisenEmbed, omegaPS]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, zero_mul, mul_zero, zero_add, one_mul, sub_zero]
      by_cases hd : d = r <;> simp [hd, hm]
  · rw [omegaPS_sq, EisenPS.ext_iff]; constructor <;> ext d
    · rw [eisen_re_mul, eisen_re_sub, eisen_re_neg, eisen_im_sub, eisen_im_neg]
      dsimp [substOmega, eisenEmbed, omegaPS]
      have h1re : (1 : EisenPS).re = 1 := rfl
      have h1im : (1 : EisenPS).im = 0 := rfl
      rw [h1re, h1im]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_sub, map_neg,
        zero_mul, mul_zero, sub_zero, neg_mul, one_mul]
      by_cases hd : d = r <;> simp [hd, hm]
    · rw [eisen_im_mul, eisen_re_sub, eisen_re_neg, eisen_im_sub, eisen_im_neg]
      dsimp [substOmega, eisenEmbed, omegaPS]
      have h1re : (1 : EisenPS).re = 1 := rfl
      have h1im : (1 : EisenPS).im = 0 := rfl
      rw [h1re, h1im]
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, map_sub, map_neg,
        zero_mul, mul_zero, sub_zero, zero_sub, neg_mul, one_mul, neg_zero, zero_add]
      by_cases hd : d = r <;> simp [hd, hm]

lemma substOmega_mul (p q : PowerSeries ℤ) : substOmega (p * q) = substOmega p * substOmega q := by
  rw [EisenPS.ext_iff]; constructor <;> ext d
  · rw [eisen_re_mul]; dsimp [substOmega]
    simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [← Finset.sum_sub_distrib]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with hd0 | hd1 | hd2
    · rw [ite_eq_left hd0]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (3 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      symm; refine Finset.sum_eq_zero fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (4 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring
    · rw [ite_eq_right (by omega), ite_eq_left hd2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (5 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring
  · rw [eisen_im_mul]; dsimp [substOmega]
    simp only [map_sub, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hmod with hd0 | hd1 | hd2
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      symm; refine Finset.sum_eq_zero fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (3 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring
    · rw [ite_eq_left hd1]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (4 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring
    · rw [ite_eq_right (by omega), ite_eq_left hd2, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hsum := Finset.mem_antidiagonal.mp hxy
      have hx : xy.1 % 3 = 0 ∨ xy.1 % 3 = 1 ∨ xy.1 % 3 = 2 := by omega
      rcases hx with h1 | h1 | h1 <;> (have h2 : xy.2 % 3 = (5 - xy.1 % 3) % 3 := by omega) <;>
        simp [h1, h2] <;> ring

lemma substOmega_pow (p : PowerSeries ℤ) (n : ℕ) : substOmega (p ^ n) = (substOmega p) ^ n := by
  induction n with
  | zero => simp [substOmega_one]
  | succ k ih => rw [pow_succ, pow_succ, substOmega_mul, ih]

lemma substOmega_substPow3 (p : PowerSeries ℤ) :
    substOmega (substPow 3 p) = eisenEmbed (substPow 3 p) := by
  rw [EisenPS.ext_iff]; constructor <;> ext d <;> dsimp [substOmega, eisenEmbed] <;>
    simp only [PowerSeries.coeff_mk, substPow_coeff, map_zero]
  · by_cases h3 : 3 ∣ d
    · have hm : d % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
      rw [ite_eq_left hm, ite_eq_left h3]
    · have hm : d % 3 ≠ 0 := fun h => h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
      rw [ite_eq_right h3, ite_eq_right hm]; split_ifs <;> simp
  · by_cases h3 : 3 ∣ d
    · have hm : d % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right h3]; split_ifs <;> simp

lemma substOmega_prod {α : Type*} (s : Finset α) (f : α → PowerSeries ℤ) :
    substOmega (∏ x ∈ s, f x) = ∏ x ∈ s, substOmega (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substOmega_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, substOmega_mul, ih]

lemma eisen_prod_three_sub (x : PowerSeries ℤ) :
    eisenEmbed (1 - x) * (1 - omegaPS * eisenEmbed x) * (1 - omegaPS ^ 2 * eisenEmbed x) =
      eisenEmbed (1 - x ^ 3) := by
  have h1 : (1 - omegaPS * eisenEmbed x) * (1 - omegaPS ^ 2 * eisenEmbed x) =
      eisenEmbed (1 + x + x ^ 2) := by
    rw [omegaPS_sq, EisenPS.ext_iff]
    have hre1 : (1 : EisenPS).re = 1 := rfl
    have him1 : (1 : EisenPS).im = 0 := rfl
    constructor
    · simp only [eisen_re_mul, eisen_im_mul, eisen_re_sub, eisen_im_sub, eisen_re_neg, eisen_im_neg, hre1, him1]
      dsimp [eisenEmbed, omegaPS]; ring
    · simp only [eisen_re_mul, eisen_im_mul, eisen_re_sub, eisen_im_sub, eisen_re_neg, eisen_im_neg, hre1, him1]
      dsimp [eisenEmbed, omegaPS]; ring
  rw [mul_assoc, h1, ← map_mul]; congr 1; ring

lemma fk1_mul_omega_mul_omega2 :
    eisenEmbed (fk 1) * substOmega (fk 1) * substOmega2 (fk 1) * eisenEmbed (fk 9) =
      eisenEmbed (fk 3 ^ 4) := by
  have heq : ∀ d : ℕ,
      (eisenEmbed (fk 1) * substOmega (fk 1) * substOmega2 (fk 1) * eisenEmbed (fk 9)).re.coeff d =
        (fk 3 ^ 4).coeff d ∧
      (eisenEmbed (fk 1) * substOmega (fk 1) * substOmega2 (fk 1) * eisenEmbed (fk 9)).im.coeff d = 0 := by
    intro d
    let N := 3 * d + 3
    have hfk1_eq : ∀ i ≤ d, (fk 1).coeff i = (fkTrunc 1 N).coeff i :=
      fun i hi => fk_coeff_eq_trunc (by omega) (by omega)
    have hfk9_eq : ∀ i ≤ d, (fk 9).coeff i = (fkTrunc 9 N).coeff i :=
      fun i hi => fk_coeff_eq_trunc (by omega) (by omega)
    have hmul_eq : ∀ (a₁ a₂ b₁ b₂ : EisenPS),
        (∀ i ≤ d, a₁.re.coeff i = a₂.re.coeff i ∧ a₁.im.coeff i = a₂.im.coeff i) →
        (∀ i ≤ d, b₁.re.coeff i = b₂.re.coeff i ∧ b₁.im.coeff i = b₂.im.coeff i) →
        ∀ i ≤ d, (a₁ * b₁).re.coeff i = (a₂ * b₂).re.coeff i ∧ (a₁ * b₁).im.coeff i = (a₂ * b₂).im.coeff i := by
      intro a₁ a₂ b₁ b₂ ha hb i hi
      rw [eisen_re_mul, eisen_re_mul, eisen_im_mul, eisen_im_mul]
      simp only [map_sub, map_add]
      constructor
      · rw [coeff_mul_eq_of_eq_le (fun j hj => (ha j (le_trans hj hi)).1) (fun j hj => (hb j (le_trans hj hi)).1),
            coeff_mul_eq_of_eq_le (fun j hj => (ha j (le_trans hj hi)).2) (fun j hj => (hb j (le_trans hj hi)).2)]
      · rw [coeff_mul_eq_of_eq_le (fun j hj => (ha j (le_trans hj hi)).1) (fun j hj => (hb j (le_trans hj hi)).2),
            coeff_mul_eq_of_eq_le (fun j hj => (ha j (le_trans hj hi)).2) (fun j hj => (hb j (le_trans hj hi)).1),
            coeff_mul_eq_of_eq_le (fun j hj => (ha j (le_trans hj hi)).2) (fun j hj => (hb j (le_trans hj hi)).2)]
    have h1 : ∀ i ≤ d, (eisenEmbed (fk 1)).re.coeff i = (eisenEmbed (fkTrunc 1 N)).re.coeff i ∧
        (eisenEmbed (fk 1)).im.coeff i = (eisenEmbed (fkTrunc 1 N)).im.coeff i := fun i hi =>
      ⟨hfk1_eq i hi, rfl⟩
    have h2 : ∀ i ≤ d, (substOmega (fk 1)).re.coeff i = (substOmega (fkTrunc 1 N)).re.coeff i ∧
        (substOmega (fk 1)).im.coeff i = (substOmega (fkTrunc 1 N)).im.coeff i := by
      intro i hi; dsimp [substOmega]; simp only [PowerSeries.coeff_mk]
      constructor <;> (split_ifs <;> simp [hfk1_eq i hi])
    have h3 : ∀ i ≤ d, (substOmega2 (fk 1)).re.coeff i = (substOmega2 (fkTrunc 1 N)).re.coeff i ∧
        (substOmega2 (fk 1)).im.coeff i = (substOmega2 (fkTrunc 1 N)).im.coeff i := by
      intro i hi; dsimp [substOmega2]; simp only [PowerSeries.coeff_mk]
      constructor <;> (split_ifs <;> simp [hfk1_eq i hi])
    have h9 : ∀ i ≤ d, (eisenEmbed (fk 9)).re.coeff i = (eisenEmbed (fkTrunc 9 N)).re.coeff i ∧
        (eisenEmbed (fk 9)).im.coeff i = (eisenEmbed (fkTrunc 9 N)).im.coeff i := fun i hi =>
      ⟨hfk9_eq i hi, rfl⟩
    have hprod_eq := hmul_eq _ _ _ _ (hmul_eq _ _ _ _ (hmul_eq _ _ _ _ h1 h2) h3) h9 d le_rfl
    have htrunc : eisenEmbed (fkTrunc 1 N) * substOmega (fkTrunc 1 N) * substOmega2 (fkTrunc 1 N) =
        eisenEmbed (∏ m ∈ Finset.Icc 1 N, if 3 ∣ m then (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) ^ 3 else (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m))) := by
      unfold fkTrunc
      rw [map_prod, substOmega_prod, ← eisenConj_substOmega, substOmega_prod]
      have hconj_prod : eisenConj (∏ m ∈ Finset.Icc 1 N, substOmega (1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * m))) =
          ∏ m ∈ Finset.Icc 1 N, eisenConj (substOmega (1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * m))) := by
        classical
        induction (Finset.Icc 1 N) using Finset.induction_on with
        | empty => simp [eisenConj_one]
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, eisenConj_mul, ih]
      rw [hconj_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [one_mul, substOmega_sub, substOmega_one, substOmega_X_pow, eisenConj_sub, eisenConj_one,
        eisenConj_mul, eisenConj_eisenEmbed]
      have hconj_pow : ∀ k : ℕ, eisenConj (omegaPS ^ k) = omegaPS ^ (2 * k) := by
        intro k; induction k with
        | zero => simp [eisenConj_one]
        | succ k ih => rw [pow_succ, eisenConj_mul, ih, eisenConj_omegaPS, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
      rw [hconj_pow m]
      by_cases h3m : 3 ∣ m
      · rw [ite_eq_left h3m]
        have hm0 : m % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3m
        have h2m0 : (2 * m) % 3 = 0 := by omega
        rw [omegaPS_pow_mod3 m, hm0, pow_zero, one_mul, omegaPS_pow_mod3 (2 * m), h2m0, pow_zero, one_mul]
        simp only [map_pow, map_sub, map_one]; ring
      · rw [ite_eq_right h3m]
        have hm : m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm with hm1 | hm2
        · have h2m : (2 * m) % 3 = 2 := by omega
          rw [omegaPS_pow_mod3 m, hm1, pow_one, omegaPS_pow_mod3 (2 * m), h2m]
          have h3e := eisen_prod_three_sub ((PowerSeries.X : PowerSeries ℤ) ^ m)
          rw [← pow_mul, mul_comm m 3] at h3e
          exact h3e
        · have h2m : (2 * m) % 3 = 1 := by omega
          rw [omegaPS_pow_mod3 m, hm2, omegaPS_pow_mod3 (2 * m), h2m, pow_one]
          have h3e := eisen_prod_three_sub ((PowerSeries.X : PowerSeries ℤ) ^ m)
          rw [← pow_mul, mul_comm m 3] at h3e
          calc eisenEmbed (1 - PowerSeries.X ^ m) * (1 - omegaPS ^ 2 * eisenEmbed (PowerSeries.X ^ m)) *
                (1 - omegaPS * eisenEmbed (PowerSeries.X ^ m))
              = eisenEmbed (1 - PowerSeries.X ^ m) * (1 - omegaPS * eisenEmbed (PowerSeries.X ^ m)) *
                (1 - omegaPS ^ 2 * eisenEmbed (PowerSeries.X ^ m)) := by ring
            _ = eisenEmbed (1 - PowerSeries.X ^ (3 * m)) := h3e
    rw [htrunc, ← map_mul] at hprod_eq
    let P1 : PowerSeries ℤ := ∏ m ∈ Finset.Icc 1 N,
      if 3 ∣ m then (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) ^ 3 else (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m))
    have hP1 : ∀ i ≤ d, (P1 * fkTrunc 9 N).coeff i = ((fk 3) ^ 4).coeff i := by
      have hsplit : P1 = (∏ j ∈ Finset.Icc 1 (d + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * j)) ^ 3) *
          (∏ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ 3 ∣ m), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m))) := by
        dsimp only [P1]
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 N) (fun m => 3 ∣ m)]
        congr 1
        · rw [Finset.prod_congr rfl (fun m hm => ite_eq_left (Finset.mem_filter.mp hm).2)]
          have himg : (Finset.Icc 1 N).filter (fun m => 3 ∣ m) = (Finset.Icc 1 (d + 1)).image (fun j => 3 * j) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, N]
            constructor
            · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
            · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
          rw [himg, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        · exact Finset.prod_congr rfl (fun m hm => ite_eq_right (Finset.mem_filter.mp hm).2)
      have hcomb : (∏ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ 3 ∣ m), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m))) *
          fkTrunc 9 (d + 1) = fkTrunc 3 N := by
        unfold fkTrunc
        have h9img : (Finset.Icc 1 N).filter (fun m => 3 ∣ m) = (Finset.Icc 1 (d + 1)).image (fun j => 3 * j) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, N]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
          · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
        have h9eq : ∏ j ∈ Finset.Icc 1 (d + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (9 * j)) =
            ∏ m ∈ (Finset.Icc 1 N).filter (fun m => 3 ∣ m), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m)) := by
          rw [h9img, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
          refine Finset.prod_congr rfl fun j _ => ?_; congr 2; ring
        rw [h9eq, mul_comm]
        exact Finset.prod_filter_mul_prod_filter_not _ _ _
      intro i hi
      have h9d : ∀ j ≤ i, (fkTrunc 9 N).coeff j = (fkTrunc 9 (d + 1)).coeff j := by
        intro j hj
        have h1 : (fkTrunc 9 N).coeff j = (fkTrunc 9 j).coeff j := fkTrunc_coeff_eq (by omega) (by omega)
        have h2 : (fkTrunc 9 (d + 1)).coeff j = (fkTrunc 9 j).coeff j := fkTrunc_coeff_eq (by omega) (by omega)
        rw [h1, h2]
      rw [coeff_mul_eq_of_eq_le (fun _ _ => rfl) h9d, hsplit, mul_assoc, hcomb, Finset.prod_pow]
      change ((fkTrunc 3 (d + 1)) ^ 3 * fkTrunc 3 N).coeff i = ((fk 3) ^ 4).coeff i
      have h3a : ∀ j ≤ i, (fkTrunc 3 (d + 1)).coeff j = (fk 3).coeff j :=
        fun j hj => (fk_coeff_eq_trunc (by omega) (by omega)).symm
      have h3b : ∀ j ≤ i, (fkTrunc 3 N).coeff j = (fk 3).coeff j :=
        fun j hj => (fk_coeff_eq_trunc (by omega) (by omega)).symm
      have hpow3 : ∀ j ≤ i, ((fkTrunc 3 (d + 1)) ^ 3).coeff j = ((fk 3) ^ 3).coeff j := by
        intro j hj
        rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
        exact coeff_mul_eq_of_eq_le
          (fun k hk => coeff_mul_eq_of_eq_le (fun l hl => h3a l (by omega)) (fun l hl => h3a l (by omega)))
          (fun k hk => h3a k (by omega))
      rw [coeff_mul_eq_of_eq_le hpow3 h3b, ← pow_succ]
    refine ⟨?_, ?_⟩
    · rw [hprod_eq.1]; exact hP1 d le_rfl
    · rw [hprod_eq.2]; rfl
  rw [EisenPS.ext_iff]; constructor <;> ext d
  · exact (heq d).1
  · exact (heq d).2

theorem fk3_cube_mul_J0_cube_sub :
    fk 3 ^ 3 * (extract3 0 jacobiCube ^ 3 - 27 * PowerSeries.X * fk 3 ^ 9) = fk 1 ^ 12 := by
  let J0 := extract3 0 jacobiCube
  have hfk1_3 : fk 1 ^ 3 = substPow 3 J0 - 3 * PowerSeries.X * substPow 3 (fk 3 ^ 3) := by
    rw [fk1_cube_eq_jacobiCube, jacobiCube_dissect]
    congr 2
    rw [← fk1_cube_eq_jacobiCube, substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  have h1 : eisenEmbed (fk 1 ^ 3) = eisenEmbed (substPow 3 J0) - eisenEmbed (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) := by
    rw [hfk1_3, map_sub]
  have h2 : substOmega (fk 1 ^ 3) = eisenEmbed (substPow 3 J0) - omegaPS * eisenEmbed (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) := by
    rw [hfk1_3, substOmega_sub, substOmega_substPow3, substOmega_mul, substOmega_mul,
      show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, substOmega_C,
      show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp, substOmega_X_pow 1,
      pow_one, substOmega_substPow3, map_mul, map_mul]; ring
  have h3 : substOmega2 (fk 1 ^ 3) = eisenEmbed (substPow 3 J0) - omegaPS ^ 2 * eisenEmbed (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) := by
    rw [← eisenConj_substOmega, h2, eisenConj_sub, eisenConj_eisenEmbed, eisenConj_mul,
      eisenConj_omegaPS, eisenConj_eisenEmbed]
  have hprod_cube : eisenEmbed (fk 1 ^ 3) * substOmega (fk 1 ^ 3) * substOmega2 (fk 1 ^ 3) =
      eisenEmbed (substPow 3 J0 ^ 3 - (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) ^ 3) := by
    rw [h1, h2, h3]
    have hfac : ∀ a b : PowerSeries ℤ,
        (eisenEmbed a - eisenEmbed b) * (eisenEmbed a - omegaPS * eisenEmbed b) *
          (eisenEmbed a - omegaPS ^ 2 * eisenEmbed b) = eisenEmbed (a ^ 3 - b ^ 3) := by
      intro a b
      have hmid : (eisenEmbed a - omegaPS * eisenEmbed b) * (eisenEmbed a - omegaPS ^ 2 * eisenEmbed b) =
          eisenEmbed (a ^ 2 + a * b + b ^ 2) := by
        rw [omegaPS_sq, EisenPS.ext_iff]
        have hre1 : (1 : EisenPS).re = 1 := rfl
        have him1 : (1 : EisenPS).im = 0 := rfl
        constructor
        · simp only [eisen_re_mul, eisen_im_mul, eisen_re_sub, eisen_im_sub, eisen_re_neg, eisen_im_neg, hre1, him1]
          dsimp [eisenEmbed, omegaPS]; ring
        · simp only [eisen_re_mul, eisen_im_mul, eisen_re_sub, eisen_im_sub, eisen_re_neg, eisen_im_neg, hre1, him1]
          dsimp [eisenEmbed, omegaPS]; ring
      rw [mul_assoc, hmid, ← map_sub, ← map_mul]; congr 1; ring
    exact hfac _ _
  have hcube_lhs : (eisenEmbed (fk 1) * substOmega (fk 1) * substOmega2 (fk 1) * eisenEmbed (fk 9)) ^ 3 =
      eisenEmbed (fk 3 ^ 4) ^ 3 := congr_arg (fun z => z ^ 3) fk1_mul_omega_mul_omega2
  have hrew : (eisenEmbed (fk 1) * substOmega (fk 1) * substOmega2 (fk 1) * eisenEmbed (fk 9)) ^ 3 =
      eisenEmbed (fk 1 ^ 3) * substOmega (fk 1 ^ 3) * substOmega2 (fk 1 ^ 3) * eisenEmbed (fk 9 ^ 3) := by
    have hcp : ∀ z : EisenPS, eisenConj (z ^ 3) = (eisenConj z) ^ 3 := by
      intro z; rw [pow_succ, pow_succ, pow_one, eisenConj_mul, eisenConj_mul]; ring
    have hs2 : substOmega2 (fk 1 ^ 3) = substOmega2 (fk 1) ^ 3 := by
      rw [← eisenConj_substOmega, substOmega_pow, hcp, eisenConj_substOmega]
    rw [map_pow, substOmega_pow, hs2, map_pow]; ring
  rw [hrew, hprod_cube, ← map_mul, ← map_pow] at hcube_lhs
  have hre : ((substPow 3 J0 ^ 3 - (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) ^ 3) * fk 9 ^ 3) =
      (fk 3 ^ 4) ^ 3 := congr_arg EisenPS.re hcube_lhs
  apply substPow_injective (by omega : 0 < 3)
  have hX3 : substPow 3 (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 3 := by
    rw [show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp, substPow_X_pow (by omega) 1]; norm_num
  have h27 : substPow 3 (27 : PowerSeries ℤ) = 27 := by
    ext d; rw [substPow_coeff]
    by_cases h3d : 3 ∣ d
    · obtain ⟨m, rfl⟩ := h3d
      rw [ite_eq_left (dvd_mul_right 3 m), show 3 * m / 3 = m by omega,
        show (27 : PowerSeries ℤ) = PowerSeries.C 27 by simp, PowerSeries.coeff_C, PowerSeries.coeff_C]
      by_cases hm : m = 0 <;> simp [hm]
    · rw [ite_eq_right h3d, show (27 : PowerSeries ℤ) = PowerSeries.C 27 by simp, PowerSeries.coeff_C,
        ite_eq_right (by intro h0; exact h3d (h0 ▸ dvd_zero 3))]
  rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_sub, substPow_pow (by omega), substPow_mul (by omega), substPow_mul (by omega),
    h27, hX3, substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  norm_num at hre ⊢
  calc fk 9 ^ 3 * (substPow 3 J0 ^ 3 - 27 * PowerSeries.X ^ 3 * fk 9 ^ 9)
      = (substPow 3 J0 ^ 3 - (3 * PowerSeries.X * substPow 3 (fk 3 ^ 3)) ^ 3) * fk 9 ^ 3 := by
        rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]; norm_num; ring
    _ = fk 3 ^ 12 := by rw [hre]; ring

lemma psMod_fk3_cube_J0_cube :
    psMod 27 (fk 3 ^ 3 * extract3 0 jacobiCube ^ 3) (fk 1 ^ 12) := by
  have h := fk3_cube_mul_J0_cube_sub
  intro d
  have hd := congr_arg (PowerSeries.coeff d) h
  rw [mul_sub, map_sub] at hd
  have hsub : (fk 3 ^ 3 * extract3 0 jacobiCube ^ 3).coeff d - (fk 1 ^ 12).coeff d =
      (fk 3 ^ 3 * (27 * PowerSeries.X * fk 3 ^ 9)).coeff d := by omega
  rw [hsub, show fk 3 ^ 3 * (27 * PowerSeries.X * fk 3 ^ 9) =
    PowerSeries.C 27 * (fk 3 ^ 3 * PowerSeries.X * fk 3 ^ 9) by simp; ring,
    PowerSeries.coeff_C_mul]
  exact dvd_mul_right 27 _

lemma psMod_fk6_cube_J02_cube :
    psMod 27 (fk 6 ^ 3 * substPow 2 (extract3 0 jacobiCube) ^ 3) (fk 2 ^ 12) := by
  have h := psMod_substPow 2 psMod_fk3_cube_J0_cube
  rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_pow (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)] at h
  norm_num at h
  exact h



/-! Part 1: substNeg (q -> -q) and extract2 (even/odd 2-dissection) -/

noncomputable def substNeg (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => (-1 : ℤ) ^ d * p.coeff d

lemma substNeg_coeff (p : PowerSeries ℤ) (d : ℕ) :
    (substNeg p).coeff d = (-1 : ℤ) ^ d * p.coeff d := by
  unfold substNeg; rw [PowerSeries.coeff_mk]

lemma substNeg_one : substNeg 1 = 1 := by
  ext d; rw [substNeg_coeff, PowerSeries.coeff_one]
  by_cases hd : d = 0 <;> simp [hd]

lemma substNeg_add (p q : PowerSeries ℤ) : substNeg (p + q) = substNeg p + substNeg q := by
  ext d; simp only [substNeg_coeff, map_add]; ring

lemma substNeg_sub (p q : PowerSeries ℤ) : substNeg (p - q) = substNeg p - substNeg q := by
  ext d; simp only [substNeg_coeff, map_sub]; ring

lemma substNeg_mul (p q : PowerSeries ℤ) : substNeg (p * q) = substNeg p * substNeg q := by
  ext d
  rw [substNeg_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
  rw [substNeg_coeff, substNeg_coeff, ← hsum, pow_add]; ring

lemma substNeg_pow (p : PowerSeries ℤ) (n : ℕ) : substNeg (p ^ n) = substNeg p ^ n := by
  induction n with
  | zero => simp [substNeg_one]
  | succ n ih => rw [pow_succ, pow_succ, substNeg_mul, ih]

lemma substNeg_prod {α : Type*} (s : Finset α) (f : α → PowerSeries ℤ) :
    substNeg (∏ i ∈ s, f i) = ∏ i ∈ s, substNeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substNeg_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, substNeg_mul, ih]

lemma substNeg_X_pow (r : ℕ) :
    substNeg ((PowerSeries.X : PowerSeries ℤ) ^ r) =
      PowerSeries.C ((-1 : ℤ) ^ r) * (PowerSeries.X : PowerSeries ℤ) ^ r := by
  ext d
  rw [substNeg_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  by_cases h : d = r <;> simp [h]

lemma substNeg_substPow_even {k : ℕ} (hk : 2 ∣ k) (p : PowerSeries ℤ) :
    substNeg (substPow k p) = substPow k p := by
  obtain ⟨m, rfl⟩ := hk
  ext d; rw [substNeg_coeff, substPow_coeff]
  by_cases h : 2 * m ∣ d
  · obtain ⟨t, rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right (2 * m) t), show 2 * m * t = 2 * (m * t) by ring, pow_mul]
    norm_num
  · rw [ite_eq_right h, mul_zero]

lemma substNeg_fk_even {k : ℕ} (hk : 2 ∣ k) : substNeg (fk k) = fk k := by
  obtain ⟨m, rfl⟩ := hk
  by_cases hm : m = 0
  · subst hm
    ext d; rw [substNeg_coeff]; unfold fk; rw [PowerSeries.coeff_mk]
    by_cases hd : d = 0
    · simp [hd]
    · simp [fkTrunc, hd]
  · rw [show 2 * m = 2 * m from rfl]
    have h := substPow_fk (k := 2) (a := m) (by omega) (by omega)
    rw [← h]
    exact substNeg_substPow_even (dvd_refl 2) (fk m)

lemma substNeg_invol (p : PowerSeries ℤ) : substNeg (substNeg p) = p := by
  ext d; rw [substNeg_coeff, substNeg_coeff, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma fk1_mul_substNeg_fk1 : fk 1 * substNeg (fk 1) * fk 4 = fk 2 ^ 3 := by
  ext d
  let N := d + 1
  have htrunc : fkTrunc 1 (2 * N) * substNeg (fkTrunc 1 (2 * N)) * fkTrunc 4 N =
      fkTrunc 2 N ^ 2 * fkTrunc 2 (2 * N) := by
    have hsplit : Finset.Icc 1 (2 * N) =
        (Finset.Icc 1 N).image (fun n => 2 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 2 * n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases he : x % 2 = 0
        · right; exact ⟨x / 2, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨(x + 1) / 2, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n => 2 * n - 1))
        ((Finset.Icc 1 N).image (fun n => 2 * n)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
      obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
      omega
    have hfk1 : fkTrunc 1 (2 * N) * substNeg (fkTrunc 1 (2 * N)) =
        ∏ n ∈ Finset.Icc 1 (2 * N), ((1 - (PowerSeries.X : PowerSeries ℤ) ^ n) *
          (1 - PowerSeries.C ((-1 : ℤ) ^ n) * (PowerSeries.X : PowerSeries ℤ) ^ n)) := by
      unfold fkTrunc
      rw [substNeg_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [one_mul, substNeg_sub, substNeg_one, substNeg_X_pow]
    rw [hfk1, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
      Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
    have hodd : (∏ n ∈ Finset.Icc 1 N,
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n - 1)) *
         (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * n - 1)) * (PowerSeries.X : PowerSeries ℤ) ^ (2 * n - 1)))) =
        ∏ n ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (2 * n - 1))) := by
      refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hneg : (-1 : ℤ) ^ (2 * n - 1) = -1 := by
        rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hneg, map_neg, map_one, show 2 * (2 * n - 1) = (2 * n - 1) + (2 * n - 1) by omega, pow_add]
      ring
    have heven : (∏ n ∈ Finset.Icc 1 N,
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n)) *
         (1 - PowerSeries.C ((-1 : ℤ) ^ (2 * n)) * (PowerSeries.X : PowerSeries ℤ) ^ (2 * n)))) =
        fkTrunc 2 N ^ 2 := by
      unfold fkTrunc; rw [sq, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [pow_mul]; norm_num
    rw [hodd, heven]
    have hcomb : (∏ n ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (2 * n - 1)))) *
        fkTrunc 4 N = fkTrunc 2 (2 * N) := by
      unfold fkTrunc
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
        Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
      congr 1
      refine Finset.prod_congr rfl fun n _ => ?_
      rw [show 2 * (2 * n) = 4 * n by ring]
    calc (∏ n ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (2 * n - 1)))) *
          fkTrunc 2 N ^ 2 * fkTrunc 4 N
        = fkTrunc 2 N ^ 2 *
          ((∏ n ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (2 * n - 1)))) * fkTrunc 4 N) := by ring
      _ = fkTrunc 2 N ^ 2 * fkTrunc 2 (2 * N) := by rw [hcomb]
  have h1 : ∀ j ≤ d, (fk 1).coeff j = (fkTrunc 1 (2 * N)).coeff j :=
    fun j hj => fk_coeff_eq_trunc (by omega) (by omega)
  have h1n : ∀ j ≤ d, (substNeg (fk 1)).coeff j = (substNeg (fkTrunc 1 (2 * N))).coeff j := by
    intro j hj; rw [substNeg_coeff, substNeg_coeff, h1 j hj]
  have h4 : ∀ j ≤ d, (fk 4).coeff j = (fkTrunc 4 N).coeff j :=
    fun j hj => fk_coeff_eq_trunc (by omega) (by omega)
  have h2a : ∀ j ≤ d, (fk 2).coeff j = (fkTrunc 2 N).coeff j :=
    fun j hj => fk_coeff_eq_trunc (by omega) (by omega)
  have h2b : ∀ j ≤ d, (fk 2).coeff j = (fkTrunc 2 (2 * N)).coeff j :=
    fun j hj => fk_coeff_eq_trunc (by omega) (by omega)
  have hlhs := coeff_mul_congr (d := d) (coeff_mul_congr (d := d) h1 h1n) h4 d (le_refl d)
  have hrhs := coeff_mul_congr (d := d) (coeff_mul_congr (d := d) h2a h2a) h2b d (le_refl d)
  rw [hlhs, htrunc]
  rw [show fk 2 ^ 3 = fk 2 * fk 2 * fk 2 by ring, hrhs, sq]

noncomputable def extract2 (r : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => p.coeff (2 * m + r)

lemma extract2_coeff (r : ℕ) (p : PowerSeries ℤ) (m : ℕ) :
    (extract2 r p).coeff m = p.coeff (2 * m + r) := by
  unfold extract2; rw [PowerSeries.coeff_mk]

lemma extract2_add (r : ℕ) (p q : PowerSeries ℤ) :
    extract2 r (p + q) = extract2 r p + extract2 r q := by
  ext m; simp [extract2_coeff]

lemma extract2_sub (r : ℕ) (p q : PowerSeries ℤ) :
    extract2 r (p - q) = extract2 r p - extract2 r q := by
  ext m; simp [extract2_coeff]

lemma extract2_neg (r : ℕ) (p : PowerSeries ℤ) :
    extract2 r (-p) = -extract2 r p := by
  ext m; simp [extract2_coeff]

lemma extract2_C_mul (r : ℕ) (c : ℤ) (p : PowerSeries ℤ) :
    extract2 r (PowerSeries.C c * p) = PowerSeries.C c * extract2 r p := by
  ext m; simp [extract2_coeff]

lemma extract2_psMod {m : ℤ} {r : ℕ} {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (extract2 r p) (extract2 r q) := fun d => by
  rw [extract2_coeff, extract2_coeff]; exact h (2 * d + r)

lemma extract2_mul_substPow2 {r : ℕ} (hr : r < 2) (p q : PowerSeries ℤ) :
    extract2 r (p * substPow 2 q) = extract2 r p * q := by
  ext m
  rw [extract2_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let f : ℕ × ℕ → ℕ × ℕ := fun ab => (2 * ab.1 + r, 2 * ab.2)
  have hsub : (Finset.antidiagonal m).image f ⊆ Finset.antidiagonal (2 * m + r) := by
    intro xy hxy
    simp only [Finset.mem_image, Finset.mem_antidiagonal] at hxy ⊢
    obtain ⟨ab, hab, rfl⟩ := hxy; dsimp [f]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (by
      intro a _ b _ hab; dsimp [f] at hab
      ext <;> [have := congr_arg Prod.fst hab; have := congr_arg Prod.snd hab] <;> omega)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    dsimp [f]; rw [extract2_coeff, substPow_coeff_mul (by omega : 0 < 2)]
  · intro xy hxy hnot
    rw [substPow_coeff]
    by_cases h2 : 2 ∣ xy.2
    · exfalso; apply hnot
      simp only [Finset.mem_image, Finset.mem_antidiagonal] at hxy ⊢
      obtain ⟨b, hb⟩ := h2
      refine ⟨((xy.1 - r) / 2, b), ?_, ?_⟩
      · omega
      · dsimp [f]; ext <;> omega
    · rw [ite_eq_right h2, mul_zero]

lemma extract2_substPow2_mul {r : ℕ} (hr : r < 2) (p q : PowerSeries ℤ) :
    extract2 r (substPow 2 p * q) = p * extract2 r q := by
  rw [mul_comm, extract2_mul_substPow2 hr, mul_comm]

lemma extract2_0_substPow2 (p : PowerSeries ℤ) : extract2 0 (substPow 2 p) = p := by
  ext m; rw [extract2_coeff, add_zero, substPow_coeff_mul (by omega : 0 < 2)]

lemma extract2_1_substPow2 (p : PowerSeries ℤ) : extract2 1 (substPow 2 p) = 0 := by
  ext m; rw [extract2_coeff, substPow_coeff, map_zero, ite_eq_right (by omega)]

lemma extract2_0_X_mul (p : PowerSeries ℤ) :
    extract2 0 (PowerSeries.X * p) = PowerSeries.X * extract2 1 p := by
  ext m
  rw [extract2_coeff, add_zero,
    show PowerSeries.X * p = p * PowerSeries.X ^ 1 by ring,
    show PowerSeries.X * extract2 1 p = extract2 1 p * PowerSeries.X ^ 1 by ring,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  rcases m with _ | m
  · simp
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), extract2_coeff,
      show m + 1 - 1 = m by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

lemma extract2_1_X_mul (p : PowerSeries ℤ) :
    extract2 1 (PowerSeries.X * p) = extract2 0 p := by
  ext m
  rw [extract2_coeff, extract2_coeff, add_zero,
    show PowerSeries.X * p = p * PowerSeries.X ^ 1 by ring,
    PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega), show 2 * m + 1 - 1 = 2 * m by omega]

lemma ps_eq_substPow2_extract2 (p : PowerSeries ℤ) :
    p = substPow 2 (extract2 0 p) + PowerSeries.X * substPow 2 (extract2 1 p) := by
  ext d
  rw [map_add, substPow_coeff,
    show PowerSeries.X * substPow 2 (extract2 1 p) = substPow 2 (extract2 1 p) * PowerSeries.X ^ 1 by ring,
    PowerSeries.coeff_mul_X_pow']
  by_cases h2 : 2 ∣ d
  · obtain ⟨m, rfl⟩ := h2
    rw [ite_eq_left (dvd_mul_right 2 m), show 2 * m / 2 = m by omega, extract2_coeff, add_zero]
    by_cases hm : 1 ≤ 2 * m
    · rw [ite_eq_left hm, substPow_coeff, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right hm, add_zero]
  · rw [ite_eq_right h2, zero_add, ite_eq_left (by omega : 1 ≤ d), substPow_coeff,
      ite_eq_left (by omega : 2 ∣ (d - 1)), extract2_coeff, show 2 * ((d - 1) / 2) + 1 = d by omega]

lemma substNeg_eq_substPow2_extract2 (p : PowerSeries ℤ) :
    substNeg p = substPow 2 (extract2 0 p) - PowerSeries.X * substPow 2 (extract2 1 p) := by
  have h := ps_eq_substPow2_extract2 p
  conv_lhs => rw [h]
  rw [substNeg_add, substNeg_substPow_even (dvd_refl 2), substNeg_mul,
    substNeg_substPow_even (dvd_refl 2),
    show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp,
    substNeg_X_pow 1]
  simp [sub_eq_add_neg]

lemma extract2_0_substNeg (p : PowerSeries ℤ) : extract2 0 (substNeg p) = extract2 0 p := by
  ext m; rw [extract2_coeff, extract2_coeff, add_zero, substNeg_coeff, pow_mul]; norm_num

lemma extract2_1_substNeg (p : PowerSeries ℤ) : extract2 1 (substNeg p) = -extract2 1 p := by
  ext m; rw [extract2_coeff, map_neg, extract2_coeff, substNeg_coeff, pow_succ, pow_mul]; norm_num

lemma extract2_0_mul (p q : PowerSeries ℤ) :
    extract2 0 (p * q) = extract2 0 p * extract2 0 q + PowerSeries.X * (extract2 1 p * extract2 1 q) := by
  conv_lhs => rw [ps_eq_substPow2_extract2 p, ps_eq_substPow2_extract2 q]
  have hrew : (substPow 2 (extract2 0 p) + PowerSeries.X * substPow 2 (extract2 1 p)) *
      (substPow 2 (extract2 0 q) + PowerSeries.X * substPow 2 (extract2 1 q)) =
      substPow 2 (extract2 0 p * extract2 0 q + PowerSeries.X * (extract2 1 p * extract2 1 q)) +
      PowerSeries.X * substPow 2 (extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q) := by
    rw [substPow_add, substPow_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
      substPow_add, substPow_mul (by omega), substPow_mul (by omega),
      show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp,
      substPow_X_pow (by omega) 1]
    simp only [pow_one]; ring
  rw [hrew, extract2_add, extract2_0_substPow2, extract2_0_X_mul, extract2_1_substPow2, mul_zero, add_zero]

lemma extract2_1_mul (p q : PowerSeries ℤ) :
    extract2 1 (p * q) = extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q := by
  conv_lhs => rw [ps_eq_substPow2_extract2 p, ps_eq_substPow2_extract2 q]
  have hrew : (substPow 2 (extract2 0 p) + PowerSeries.X * substPow 2 (extract2 1 p)) *
      (substPow 2 (extract2 0 q) + PowerSeries.X * substPow 2 (extract2 1 q)) =
      substPow 2 (extract2 0 p * extract2 0 q + PowerSeries.X * (extract2 1 p * extract2 1 q)) +
      PowerSeries.X * substPow 2 (extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q) := by
    rw [substPow_add, substPow_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
      substPow_add, substPow_mul (by omega), substPow_mul (by omega),
      show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp,
      substPow_X_pow (by omega) 1]
    simp only [pow_one]; ring
  rw [hrew, extract2_add, extract2_1_substPow2, zero_add, extract2_1_X_mul, extract2_0_substPow2]

/-! Part 2: phiPos and the 2-dissection of fk 1 ^ 4 -/

noncomputable def phiPos : PowerSeries ℤ := substNeg phiNeg

lemma phiPos_coeff (d : ℕ) :
    phiPos.coeff d = (if d = 0 then 1 else 0) +
      ∑ k ∈ Finset.Icc 1 d, if k * k = d then 2 else 0 := by
  unfold phiPos phiNeg
  rw [substNeg_coeff, PowerSeries.coeff_mk, mul_add, Finset.mul_sum]
  congr 1
  · by_cases hd : d = 0 <;> simp [hd, eq_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k * k = d
    · rw [ite_eq_left hk, ite_eq_left hk, ← hk]
      have hpar : (-1 : ℤ) ^ (k * k) * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add]
        have hev : 2 ∣ (k * k + k) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨2 * t * t + t, by ring⟩
          · exact ⟨2 * t * t + 3 * t + 1, by ring⟩
        obtain ⟨m, hm⟩ := hev; rw [hm, pow_mul]; norm_num
      calc (-1 : ℤ) ^ (k * k) * (2 * (-1 : ℤ) ^ k) = 2 * ((-1 : ℤ) ^ (k * k) * (-1 : ℤ) ^ k) := by ring
        _ = 2 := by rw [hpar, mul_one]
    · simp [hk]

lemma phiPos_mul_fk1_sq_fk4_sq : phiPos * fk 1 ^ 2 * fk 4 ^ 2 = fk 2 ^ 5 := by
  have h1 := congr_arg substNeg fk1_sq_eq_fk2_mul_phiNeg
  rw [substNeg_pow, substNeg_mul, substNeg_fk_even (dvd_refl 2)] at h1
  change substNeg (fk 1) ^ 2 = fk 2 * phiPos at h1
  have h2 := fk1_mul_substNeg_fk1
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 2) (fk_coeff_zero 2)
  calc fk 2 * (phiPos * fk 1 ^ 2 * fk 4 ^ 2)
      = (fk 2 * phiPos) * (fk 1 * fk 4) ^ 2 := by ring
    _ = substNeg (fk 1) ^ 2 * (fk 1 * fk 4) ^ 2 := by rw [← h1]
    _ = (fk 1 * substNeg (fk 1) * fk 4) ^ 2 := by ring
    _ = (fk 2 ^ 3) ^ 2 := by rw [h2]
    _ = fk 2 * fk 2 ^ 5 := by ring

lemma phiNeg_coeff_intIcc (d : ℕ) :
    phiNeg.coeff d = ∑ m ∈ intIcc d, if m * m = (d : ℤ) then (-1 : ℤ) ^ m.natAbs else 0 := by
  unfold phiNeg; rw [PowerSeries.coeff_mk]
  have hsplit : intIcc d = {0} ∪ ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    ext x; simp only [mem_intIcc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · left; exact hx0
      · right
        by_cases hxp : 0 < x
        · left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hd1 : Disjoint ({0} : Finset ℤ)
      ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨k, ⟨h1, _⟩, hk⟩ | ⟨k, ⟨h1, _⟩, hk⟩) <;> omega
  have hd2 : Disjoint ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
    obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
    ← Finset.sum_add_distrib]
  congr 1
  · by_cases hd : d = 0 <;> simp [hd, eq_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hnat : (-(k : ℤ)).natAbs = k := by omega
    have hmul : (-(k : ℤ)) * (-(k : ℤ)) = (k : ℤ) * (k : ℤ) := by ring
    rw [hnat, hmul, Int.natAbs_natCast]
    by_cases h : k * k = d
    · have hz : (k : ℤ) * (k : ℤ) = (d : ℤ) := by exact_mod_cast h
      rw [ite_eq_left h, ite_eq_left hz]; ring
    · have hz : (k : ℤ) * (k : ℤ) ≠ (d : ℤ) := by intro heq; apply h; exact_mod_cast heq
      rw [ite_eq_right h, ite_eq_right hz, add_zero]

lemma phiPos_coeff_intIcc (d : ℕ) :
    phiPos.coeff d = ∑ m ∈ intIcc d, if m * m = (d : ℤ) then (1 : ℤ) else 0 := by
  rw [phiPos_coeff]
  have hsplit : intIcc d = {0} ∪ ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    ext x; simp only [mem_intIcc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · left; exact hx0
      · right
        by_cases hxp : 0 < x
        · left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hd1 : Disjoint ({0} : Finset ℤ)
      ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨k, ⟨h1, _⟩, hk⟩ | ⟨k, ⟨h1, _⟩, hk⟩) <;> omega
  have hd2 : Disjoint ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
    obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega),
    ← Finset.sum_add_distrib]
  congr 1
  · by_cases hd : d = 0 <;> simp [hd, eq_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (-(k : ℤ)) * (-(k : ℤ)) = (k : ℤ) * (k : ℤ) := by ring
    rw [hmul]
    by_cases h : k * k = d
    · have hz : (k : ℤ) * (k : ℤ) = (d : ℤ) := by exact_mod_cast h
      rw [ite_eq_left h, ite_eq_left hz]; ring
    · have hz : (k : ℤ) * (k : ℤ) ≠ (d : ℤ) := by intro heq; apply h; exact_mod_cast heq
      rw [ite_eq_right h, ite_eq_right hz, add_zero]

lemma phiNeg_two_dissect :
    phiNeg = substPow 4 phiPos - 2 * PowerSeries.X * substPow 8 psi := by
  ext d
  rw [map_sub, substPow_coeff,
    show (2 : PowerSeries ℤ) * PowerSeries.X * substPow 8 psi =
      PowerSeries.C (2 : ℤ) * (substPow 8 psi * PowerSeries.X ^ 1) by simp; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  by_cases h2 : 2 ∣ d
  · have h1 : (if 1 ≤ d then (substPow 8 psi).coeff (d - 1) else 0) = 0 := by
      by_cases hd1 : 1 ≤ d
      · rw [ite_eq_left hd1, substPow_coeff, ite_eq_right (by omega : ¬ 8 ∣ (d - 1))]
      · rw [ite_eq_right hd1]
    rw [h1, mul_zero, sub_zero]
    by_cases h4 : 4 ∣ d
    · rw [ite_eq_left h4]
      obtain ⟨m, rfl⟩ := h4
      rw [show 4 * m / 4 = m by omega, phiPos_coeff]
      unfold phiNeg; rw [PowerSeries.coeff_mk]
      congr 1
      · by_cases hm : m = 0 <;> simp [hm]
      · let img := (Finset.Icc 1 m).image (fun k => 2 * k)
        have hsub : img ⊆ Finset.Icc 1 (4 * m) := by
          intro x hx; simp only [img, Finset.mem_image, Finset.mem_Icc] at hx ⊢
          obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hx; omega
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_mul]; norm_num
          by_cases hk : k * k = m
          · rw [ite_eq_left (by nlinarith), ite_eq_left hk]
          · rw [ite_eq_right (by intro heq; apply hk; nlinarith), ite_eq_right hk]
        · intro x hx hnot
          by_cases hsq : x * x = 4 * m
          · exfalso; apply hnot
            simp only [img, Finset.mem_image, Finset.mem_Icc] at hx ⊢
            have hx2 : 2 ∣ x := by
              rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨t, by ring⟩
              · exfalso; have : (2 * t + 1) * (2 * t + 1) = 4 * (t * t + t) + 1 := by ring
                omega
            obtain ⟨k, rfl⟩ := hx2
            refine ⟨k, ⟨by omega, ?_⟩, rfl⟩
            have : k * k = m := by nlinarith
            nlinarith
          · rw [ite_eq_right hsq]
    · rw [ite_eq_right h4]
      unfold phiNeg; rw [PowerSeries.coeff_mk]
      have hd0 : d ≠ 0 := by intro h; exact h4 (h ▸ dvd_zero 4)
      rw [ite_eq_right hd0, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * k ≠ d := by
        intro hsq
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · apply h4; exact ⟨t * t, by linarith⟩
        · obtain ⟨m, hm⟩ := h2
          have : (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
          omega
      rw [ite_eq_right hne]
  · rw [ite_eq_right (by omega : ¬ 4 ∣ d), zero_sub, ite_eq_left (by omega : 1 ≤ d), substPow_coeff]
    by_cases h8 : 8 ∣ (d - 1)
    · rw [ite_eq_left h8]
      obtain ⟨m, hm⟩ := h8
      have hd : d = 8 * m + 1 := by omega
      rw [show (d - 1) / 8 = m by omega]
      unfold phiNeg psi; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right (by omega), zero_add,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      let img := (Finset.range (m + 1)).image (fun k => 2 * k + 1)
      have hsub : img ⊆ Finset.Icc 1 d := by
        intro x hx; simp only [img, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hx ⊢
        obtain ⟨k, hk, rfl⟩ := hx; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hodd_sq : (2 * k + 1) * (2 * k + 1) = 8 * (k * (k + 1) / 2) + 1 := by
          have hev : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
          obtain ⟨t, ht⟩ := hev
          have hdiv : k * (k + 1) / 2 = t := by omega
          rw [hdiv]; nlinarith
        have hneg : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hodd_sq, hd, hneg]
        by_cases h : k * (k + 1) / 2 = m
        · rw [ite_eq_left (by omega), ite_eq_left h]; ring
        · rw [ite_eq_right (by omega), ite_eq_right h]; ring
      · intro x hx hnot
        by_cases hsq : x * x = d
        · exfalso; apply hnot
          simp only [img, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hx ⊢
          rcases Nat.even_or_odd x with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exfalso
            have h4 : (t + t) * (t + t) = 4 * (t * t) := by ring
            rw [h4] at hsq; omega
          · refine ⟨t, ?_, rfl⟩
            have htm : t * (t + 1) = 2 * m := by nlinarith
            rcases t with _ | t <;> nlinarith
        · rw [ite_eq_right hsq]
    · rw [ite_eq_right h8, mul_zero, neg_zero]
      unfold phiNeg; rw [PowerSeries.coeff_mk, ite_eq_right (by omega), zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * k ≠ d := by
        intro hsq
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · apply h2; exact ⟨2 * t * t, by linarith⟩
        · apply h8
          have hev : 2 ∣ t * (t + 1) := Nat.even_mul_succ_self t |>.two_dvd
          obtain ⟨r, hr⟩ := hev
          have hsq2 : (2 * t + 1) * (2 * t + 1) = 4 * (t * (t + 1)) + 1 := by ring
          rw [hr] at hsq2
          exact ⟨r, by omega⟩
      rw [ite_eq_right hne]

lemma extract2_0_phiNeg_sq : extract2 0 (phiNeg ^ 2) = phiPos ^ 2 := by
  ext d
  rw [extract2_coeff, add_zero, sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hlhs : ∑ x ∈ Finset.antidiagonal (2 * d), phiNeg.coeff x.1 * phiNeg.coeff x.2 =
      ∑ m ∈ intIcc (2 * d), ∑ n ∈ intIcc (2 * d),
        if m * m + n * n = (2 * d : ℤ) then (-1 : ℤ) ^ (m.natAbs + n.natAbs) else 0 := by
    have h1 : ∀ a b : ℕ, a + b = 2 * d →
        phiNeg.coeff a * phiNeg.coeff b =
        ∑ m ∈ intIcc (2 * d), ∑ n ∈ intIcc (2 * d),
          if m * m = (a : ℤ) ∧ n * n = (b : ℤ) then (-1 : ℤ) ^ (m.natAbs + n.natAbs) else 0 := by
      intro a b hab
      have ha : phiNeg.coeff a = ∑ m ∈ intIcc (2 * d), if m * m = (a : ℤ) then (-1 : ℤ) ^ m.natAbs else 0 := by
        rw [phiNeg_coeff_intIcc]
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro x _ hnot
        have : x * x ≠ (a : ℤ) := by
          intro h; apply hnot; rw [mem_intIcc]
          have : x.natAbs * x.natAbs = a := by
            have : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := by
              rcases le_or_gt 0 x with hx0 | hx0
              · rw [Int.natAbs_of_nonneg hx0]
              · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hx0)]; ring
            exact_mod_cast this.trans h
          have : x.natAbs ≤ a := by
            rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
            · omega
            · nlinarith
          omega
        rw [ite_eq_right this]
      have hb : phiNeg.coeff b = ∑ n ∈ intIcc (2 * d), if n * n = (b : ℤ) then (-1 : ℤ) ^ n.natAbs else 0 := by
        rw [phiNeg_coeff_intIcc]
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro x _ hnot
        have : x * x ≠ (b : ℤ) := by
          intro h; apply hnot; rw [mem_intIcc]
          have : x.natAbs * x.natAbs = b := by
            have : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := by
              rcases le_or_gt 0 x with hx0 | hx0
              · rw [Int.natAbs_of_nonneg hx0]
              · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hx0)]; ring
            exact_mod_cast this.trans h
          have : x.natAbs ≤ b := by
            rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
            · omega
            · nlinarith
          omega
        rw [ite_eq_right this]
      rw [ha, hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hm : m * m = (a : ℤ) <;> by_cases hn : n * n = (b : ℤ) <;> simp [hm, hn, pow_add]
    calc ∑ x ∈ Finset.antidiagonal (2 * d), phiNeg.coeff x.1 * phiNeg.coeff x.2
        = ∑ x ∈ Finset.antidiagonal (2 * d), ∑ m ∈ intIcc (2 * d), ∑ n ∈ intIcc (2 * d),
            if m * m = (x.1 : ℤ) ∧ n * n = (x.2 : ℤ) then (-1 : ℤ) ^ (m.natAbs + n.natAbs) else 0 :=
          Finset.sum_congr rfl fun x hx => h1 x.1 x.2 (Finset.mem_antidiagonal.mp hx)
      _ = ∑ m ∈ intIcc (2 * d), ∑ n ∈ intIcc (2 * d), ∑ x ∈ Finset.antidiagonal (2 * d),
            if m * m = (x.1 : ℤ) ∧ n * n = (x.2 : ℤ) then (-1 : ℤ) ^ (m.natAbs + n.natAbs) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ intIcc (2 * d), ∑ n ∈ intIcc (2 * d),
            if m * m + n * n = (2 * d : ℤ) then (-1 : ℤ) ^ (m.natAbs + n.natAbs) else 0 := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          by_cases hsum : m * m + n * n = (2 * d : ℤ)
          · rw [ite_eq_left hsum]
            have hm0 : 0 ≤ m * m := mul_self_nonneg m
            have hn0 : 0 ≤ n * n := mul_self_nonneg n
            let x0 : ℕ × ℕ := ((m * m).toNat, (n * n).toNat)
            have hx0 : x0 ∈ Finset.antidiagonal (2 * d) := by
              rw [Finset.mem_antidiagonal]; dsimp [x0]; omega
            rw [Finset.sum_eq_single x0]
            · rw [ite_eq_left ⟨by dsimp [x0]; omega, by dsimp [x0]; omega⟩]
            · intro x _ hne
              rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne
              dsimp [x0]; ext <;> omega
            · intro h; exact absurd hx0 h
          · rw [ite_eq_right hsum]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hxd := Finset.mem_antidiagonal.mp hx
            rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega
  have hrhs : ∑ x ∈ Finset.antidiagonal d, phiPos.coeff x.1 * phiPos.coeff x.2 =
      ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, if u * u + v * v = (d : ℤ) then (1 : ℤ) else 0 := by
    have h1 : ∀ a b : ℕ, a + b = d →
        phiPos.coeff a * phiPos.coeff b =
        ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, if u * u = (a : ℤ) ∧ v * v = (b : ℤ) then (1 : ℤ) else 0 := by
      intro a b hab
      have ha : phiPos.coeff a = ∑ u ∈ intIcc d, if u * u = (a : ℤ) then (1 : ℤ) else 0 := by
        rw [phiPos_coeff_intIcc]
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro x _ hnot
        have : x * x ≠ (a : ℤ) := by
          intro h; apply hnot; rw [mem_intIcc]
          have : x.natAbs * x.natAbs = a := by
            have : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := by
              rcases le_or_gt 0 x with hx0 | hx0
              · rw [Int.natAbs_of_nonneg hx0]
              · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hx0)]; ring
            exact_mod_cast this.trans h
          have : x.natAbs ≤ a := by
            rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
            · omega
            · nlinarith
          omega
        rw [ite_eq_right this]
      have hb : phiPos.coeff b = ∑ v ∈ intIcc d, if v * v = (b : ℤ) then (1 : ℤ) else 0 := by
        rw [phiPos_coeff_intIcc]
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro x _ hnot
        have : x * x ≠ (b : ℤ) := by
          intro h; apply hnot; rw [mem_intIcc]
          have : x.natAbs * x.natAbs = b := by
            have : (x.natAbs : ℤ) * (x.natAbs : ℤ) = x * x := by
              rcases le_or_gt 0 x with hx0 | hx0
              · rw [Int.natAbs_of_nonneg hx0]
              · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt hx0)]; ring
            exact_mod_cast this.trans h
          have : x.natAbs ≤ b := by
            rcases Nat.eq_zero_or_pos x.natAbs with h0 | hp
            · omega
            · nlinarith
          omega
        rw [ite_eq_right this]
      rw [ha, hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : u * u = (a : ℤ) <;> by_cases hv : v * v = (b : ℤ) <;> simp [hu, hv]
    calc ∑ x ∈ Finset.antidiagonal d, phiPos.coeff x.1 * phiPos.coeff x.2
        = ∑ x ∈ Finset.antidiagonal d, ∑ u ∈ intIcc d, ∑ v ∈ intIcc d,
            if u * u = (x.1 : ℤ) ∧ v * v = (x.2 : ℤ) then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun x hx => h1 x.1 x.2 (Finset.mem_antidiagonal.mp hx)
      _ = ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ x ∈ Finset.antidiagonal d,
            if u * u = (x.1 : ℤ) ∧ v * v = (x.2 : ℤ) then (1 : ℤ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, if u * u + v * v = (d : ℤ) then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases hsum : u * u + v * v = (d : ℤ)
          · rw [ite_eq_left hsum]
            have hu0 : 0 ≤ u * u := mul_self_nonneg u
            have hv0 : 0 ≤ v * v := mul_self_nonneg v
            let x0 : ℕ × ℕ := ((u * u).toNat, (v * v).toNat)
            have hx0 : x0 ∈ Finset.antidiagonal d := by
              rw [Finset.mem_antidiagonal]; dsimp [x0]; omega
            rw [Finset.sum_eq_single x0]
            · rw [ite_eq_left ⟨by dsimp [x0]; omega, by dsimp [x0]; omega⟩]
            · intro x _ hne
              rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne
              dsimp [x0]; ext <;> omega
            · intro h; exact absurd hx0 h
          · rw [ite_eq_right hsum]
            refine Finset.sum_eq_zero fun x hx => ?_
            have hxd := Finset.mem_antidiagonal.mp hx
            rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega
  rw [hlhs, hrhs, ← Finset.sum_product', ← Finset.sum_product']
  let S1 := (intIcc (2 * d) ×ˢ intIcc (2 * d)).filter (fun mn : ℤ × ℤ => mn.1 * mn.1 + mn.2 * mn.2 = (2 * d : ℤ))
  let S2 := (intIcc d ×ˢ intIcc d).filter (fun uv : ℤ × ℤ => uv.1 * uv.1 + uv.2 * uv.2 = (d : ℤ))
  have hL : (∑ x ∈ intIcc (2 * d) ×ˢ intIcc (2 * d),
      if x.1 * x.1 + x.2 * x.2 = (2 * d : ℤ) then (-1 : ℤ) ^ (x.1.natAbs + x.2.natAbs) else 0) =
      ∑ _x ∈ S1, (1 : ℤ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 * x.1 + x.2 * x.2 = (2 * d : ℤ) := (Finset.mem_filter.mp hx).2
    have hpar : 2 ∣ (x.1.natAbs + x.2.natAbs) := by
      have h1 : (x.1.natAbs : ℤ) * x.1.natAbs + (x.2.natAbs : ℤ) * x.2.natAbs = 2 * d := by
        have hx1 : (x.1.natAbs : ℤ) * x.1.natAbs = x.1 * x.1 := by
          rcases le_or_gt 0 x.1 with h | h
          · rw [Int.natAbs_of_nonneg h]
          · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
        have hx2 : (x.2.natAbs : ℤ) * x.2.natAbs = x.2 * x.2 := by
          rcases le_or_gt 0 x.2 with h | h
          · rw [Int.natAbs_of_nonneg h]
          · rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h)]; ring
        linarith
      have h2 : x.1.natAbs * x.1.natAbs + x.2.natAbs * x.2.natAbs = 2 * d := by exact_mod_cast h1
      rcases Nat.even_or_odd x.1.natAbs with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Nat.even_or_odd x.2.natAbs with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨a + b, by omega⟩
      · exfalso; rw [ha, hb] at h2
        have : (a + a) * (a + a) + (2 * b + 1) * (2 * b + 1) = 2 * (2 * a * a + 2 * b * b + 2 * b) + 1 := by ring
        omega
      · exfalso; rw [ha, hb] at h2
        have : (2 * a + 1) * (2 * a + 1) + (b + b) * (b + b) = 2 * (2 * a * a + 2 * a + 2 * b * b) + 1 := by ring
        omega
      · exact ⟨a + b + 1, by omega⟩
    obtain ⟨k, hk⟩ := hpar; rw [hk, pow_mul]; norm_num
  have hR : (∑ x ∈ intIcc d ×ˢ intIcc d,
      if x.1 * x.1 + x.2 * x.2 = (d : ℤ) then (1 : ℤ) else 0) = ∑ _x ∈ S2, (1 : ℤ) := by
    rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun mn _ => ((mn.1 + mn.2) / 2, (mn.1 - mn.2) / 2)) ?_ ?_ ?_ ?_
  · intro mn hmn
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hmn ⊢
    obtain ⟨_, hsum⟩ := hmn
    have hpar : (mn.1 + mn.2) % 2 = 0 := by
      have hsq2 : (mn.1 + mn.2) * (mn.1 + mn.2) = 2 * ((d : ℤ) + mn.1 * mn.2) := by linarith
      have hm := Int.emod_two_eq_zero_or_one (mn.1 + mn.2)
      rcases hm with h0 | h1
      · exact h0
      · exfalso
        set q := (mn.1 + mn.2) / 2
        have hq : mn.1 + mn.2 = 2 * q + 1 := by omega
        rw [hq] at hsq2
        have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
        omega
    have hpar2 : (mn.1 - mn.2) % 2 = 0 := by omega
    have hu : 2 * ((mn.1 + mn.2) / 2) = mn.1 + mn.2 := by omega
    have hv : 2 * ((mn.1 - mn.2) / 2) = mn.1 - mn.2 := by omega
    have hsq : ((mn.1 + mn.2) / 2) * ((mn.1 + mn.2) / 2) +
        ((mn.1 - mn.2) / 2) * ((mn.1 - mn.2) / 2) = (d : ℤ) := by nlinarith
    refine ⟨⟨?_, ?_⟩, hsq⟩
    · have : ((mn.1 + mn.2) / 2) * ((mn.1 + mn.2) / 2) ≤ (d : ℤ) := by nlinarith
      constructor <;> nlinarith
    · have : ((mn.1 - mn.2) / 2) * ((mn.1 - mn.2) / 2) ≤ (d : ℤ) := by nlinarith
      constructor <;> nlinarith
  · intro a ha b hb hab
    simp only [S1, Finset.mem_filter] at ha hb
    have ha1 : (a.1 + a.2) % 2 = 0 := by
      have hsq2 : (a.1 + a.2) * (a.1 + a.2) = 2 * ((d : ℤ) + a.1 * a.2) := by linarith [ha.2]
      rcases Int.emod_two_eq_zero_or_one (a.1 + a.2) with h0 | h1
      · exact h0
      · exfalso
        set q := (a.1 + a.2) / 2
        have hq : a.1 + a.2 = 2 * q + 1 := by omega
        rw [hq] at hsq2
        have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
        omega
    have hb1 : (b.1 + b.2) % 2 = 0 := by
      have hsq2 : (b.1 + b.2) * (b.1 + b.2) = 2 * ((d : ℤ) + b.1 * b.2) := by linarith [hb.2]
      rcases Int.emod_two_eq_zero_or_one (b.1 + b.2) with h0 | h1
      · exact h0
      · exfalso
        set q := (b.1 + b.2) / 2
        have hq : b.1 + b.2 = 2 * q + 1 := by omega
        rw [hq] at hsq2
        have : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
        omega
    have h1 := congr_arg Prod.fst hab; dsimp at h1
    have h2 := congr_arg Prod.snd hab; dsimp at h2
    ext <;> omega
  · intro uv huv
    simp only [S1, S2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at huv ⊢
    refine ⟨(uv.1 + uv.2, uv.1 - uv.2), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by nlinarith [huv.2]⟩, ?_⟩
    ext <;> dsimp <;> omega
  · intro _ _; rfl

lemma substPow_substPow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (p : PowerSeries ℤ) :
    substPow a (substPow b p) = substPow (a * b) p := by
  ext d; rw [substPow_coeff, substPow_coeff]
  by_cases hab : a * b ∣ d
  · obtain ⟨m, rfl⟩ := hab
    have ha' : a ∣ a * b * m := ⟨b * m, by ring⟩
    rw [ite_eq_left ha', show a * b * m / a = b * m by rw [mul_assoc, Nat.mul_div_cancel_left _ ha],
      ite_eq_left (dvd_mul_right b m), Nat.mul_div_cancel_left m hb,
      substPow_coeff_mul (Nat.mul_pos ha hb)]
  · rw [substPow_coeff, ite_eq_right hab]
    by_cases ha' : a ∣ d
    · obtain ⟨q, rfl⟩ := ha'
      rw [ite_eq_left (dvd_mul_right a q), Nat.mul_div_cancel_left q ha,
        ite_eq_right (by intro ⟨m, hm⟩; apply hab; exact ⟨m, by rw [hm]; ring⟩)]
    · rw [ite_eq_right ha']

lemma substPow_C {k : ℕ} (hk : 0 < k) (c : ℤ) :
    substPow k (PowerSeries.C c) = PowerSeries.C c := by
  ext d; rw [substPow_coeff]
  rcases d with _ | d
  · simp [PowerSeries.coeff_C]
  · rw [PowerSeries.coeff_C, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero d)]
    by_cases h : k ∣ d + 1
    · rw [ite_eq_left h, ite_eq_right (by
        intro h0; obtain ⟨m, hm⟩ := h
        have hm0 : m = 0 := by rw [hm, Nat.mul_div_cancel_left m hk] at h0; exact h0
        rw [hm0, mul_zero] at hm; omega)]
    · rw [ite_eq_right h]

lemma extract2_1_phiNeg_sq :
    extract2 1 (phiNeg ^ 2) = -4 * substPow 2 phiPos * substPow 4 psi := by
  have h := phiNeg_two_dissect
  have h4 : substPow 4 phiPos = substPow 2 (substPow 2 phiPos) := by
    rw [substPow_substPow (by omega) (by omega)]
  have h8 : (2 : PowerSeries ℤ) * PowerSeries.X * substPow 8 psi =
      PowerSeries.X * substPow 2 (2 * substPow 4 psi) := by
    rw [substPow_mul (by omega), substPow_substPow (by omega) (by omega),
      show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, substPow_C (by omega)]
    ring
  have hev : extract2 0 phiNeg = substPow 2 phiPos := by
    rw [h, extract2_sub, h4, extract2_0_substPow2, h8, extract2_0_X_mul, extract2_1_substPow2, mul_zero, sub_zero]
  have hodd : extract2 1 phiNeg = -2 * substPow 4 psi := by
    rw [h, extract2_sub, h4, extract2_1_substPow2, zero_sub, h8, extract2_1_X_mul, extract2_0_substPow2]
    ring
  rw [sq, extract2_1_mul, hev, hodd]; ring

lemma extract2_0_fk1_pow4 :
    extract2 0 (fk 1 ^ 4) * fk 1 ^ 2 * fk 4 ^ 4 = fk 2 ^ 10 := by
  have h4 : fk 1 ^ 4 = substPow 2 (fk 1 ^ 2) * phiNeg ^ 2 := by
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega),
      show fk 1 ^ 4 = (fk 1 ^ 2) ^ 2 by ring, fk1_sq_eq_fk2_mul_phiNeg]; ring
  rw [h4, extract2_substPow2_mul (by omega), extract2_0_phiNeg_sq]
  have hp := phiPos_mul_fk1_sq_fk4_sq
  calc fk 1 ^ 2 * phiPos ^ 2 * fk 1 ^ 2 * fk 4 ^ 4
      = (phiPos * fk 1 ^ 2 * fk 4 ^ 2) ^ 2 := by ring
    _ = (fk 2 ^ 5) ^ 2 := by rw [hp]
    _ = fk 2 ^ 10 := by ring

lemma extract2_1_fk1_pow4 :
    extract2 1 (fk 1 ^ 4) * fk 2 ^ 2 = -4 * fk 1 ^ 2 * fk 4 ^ 4 := by
  have h4 : fk 1 ^ 4 = substPow 2 (fk 1 ^ 2) * phiNeg ^ 2 := by
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega),
      show fk 1 ^ 4 = (fk 1 ^ 2) ^ 2 by ring, fk1_sq_eq_fk2_mul_phiNeg]; ring
  rw [h4, extract2_substPow2_mul (by omega), extract2_1_phiNeg_sq]
  have hp2 := congr_arg (substPow 2) phiPos_mul_fk1_sq_fk4_sq
  rw [substPow_mul (by omega), substPow_mul (by omega), substPow_pow (by omega),
    substPow_pow (by omega), substPow_pow (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega),
    substPow_fk (by omega) (by omega)] at hp2
  norm_num at hp2
  have hpsi4 := congr_arg (substPow 4) fk2_sq_eq_fk1_mul_psi
  rw [substPow_pow (by omega), substPow_mul (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at hpsi4
  norm_num at hpsi4
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 4 * fk 8 ^ 2) (by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      fk_coeff_zero, sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      fk_coeff_zero]; norm_num)
  calc (fk 4 * fk 8 ^ 2) * (fk 1 ^ 2 * (-4 * substPow 2 phiPos * substPow 4 psi) * fk 2 ^ 2)
      = -4 * fk 1 ^ 2 * (substPow 2 phiPos * fk 2 ^ 2 * fk 8 ^ 2) * (fk 4 * substPow 4 psi) := by ring
    _ = -4 * fk 1 ^ 2 * fk 4 ^ 5 * fk 8 ^ 2 := by rw [hp2, ← hpsi4]
    _ = (fk 4 * fk 8 ^ 2) * (-4 * fk 1 ^ 2 * fk 4 ^ 4) := by ring


/-! Part 3: Euler's Pentagonal Number Theorem -/

noncomputable def pentSeries : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (if d = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k + 1) / 2 = d then (-1 : ℤ) ^ k else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k - 1) / 2 = d then (-1 : ℤ) ^ k else 0)

lemma pentSeries_coeff_intIcc (d : ℕ) :
    pentSeries.coeff d =
      ∑ k ∈ intIcc d, if k * (3 * k + 1) = (2 * d : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
  unfold pentSeries; rw [PowerSeries.coeff_mk]
  have hsplit : intIcc d = {0} ∪ ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    ext x; simp only [mem_intIcc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases hx0 : x = 0
      · left; exact hx0
      · right
        by_cases hxp : 0 < x
        · left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hd1 : Disjoint ({0} : Finset ℤ)
      ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨k, ⟨h1, _⟩, hk⟩ | ⟨k, ⟨h1, _⟩, hk⟩) <;> omega
  have hd2 : Disjoint ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
    obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
    Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega), ← add_assoc]
  congr 1
  · congr 1
    · by_cases hd : d = 0 <;> simp [hd, eq_comm]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Int.natAbs_natCast]
      have hev : 2 ∣ k * (3 * k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (3 * (t + t) + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      obtain ⟨m, hm⟩ := hev
      have hdiv : k * (3 * k + 1) / 2 = m := by omega
      have hz : (k : ℤ) * (3 * (k : ℤ) + 1) = (2 * m : ℤ) := by exact_mod_cast hm
      rw [hdiv, hz]
      by_cases h : m = d
      · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast congr_arg (2 * ·) h)]
      · rw [ite_eq_right h, ite_eq_right (by intro heq; apply h; omega)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hnat : (-(k : ℤ)).natAbs = k := by omega
    rw [hnat]
    have hev := two_dvd_mul_three_sub_one k hk1
    obtain ⟨m, hm⟩ := hev
    have hdiv : k * (3 * k - 1) / 2 = m := by omega
    have hz : (-(k : ℤ)) * (3 * (-(k : ℤ)) + 1) = (2 * m : ℤ) := by
      have hm' : (k : ℤ) * (3 * (k : ℤ) - 1) = (2 * m : ℤ) := by
        have h1 : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by omega
        have h2 : ((k * (3 * k - 1) : ℕ) : ℤ) = (2 * m : ℤ) := by exact_mod_cast hm
        rw [Nat.cast_mul, h1] at h2; exact h2
      linarith
    rw [hdiv, hz]
    by_cases h : m = d
    · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast congr_arg (2 * ·) h)]
    · rw [ite_eq_right h, ite_eq_right (by intro heq; apply h; omega)]

lemma pent_bound {k : ℤ} {d : ℕ} (h : k * (3 * k + 1) = (2 * d : ℤ)) :
    -(d : ℤ) ≤ k ∧ k ≤ (d : ℤ) := by
  rcases le_or_gt 0 k with hk | hk
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma pent_even_pos (k : ℤ) : 0 ≤ k * (3 * k + 1) ∧ 2 ∣ k * (3 * k + 1) := by
  refine ⟨by rcases le_or_gt 0 k with h | h <;> nlinarith, ?_⟩
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · refine ⟨(k / 2) * (3 * k + 1), ?_⟩
    have hk2 : 2 * (k / 2) = k := by omega
    calc k * (3 * k + 1) = (2 * (k / 2)) * (3 * k + 1) := by rw [hk2]
      _ = 2 * ((k / 2) * (3 * k + 1)) := by ring
  · refine ⟨k * ((3 * k + 1) / 2), ?_⟩
    have hk2 : 2 * ((3 * k + 1) / 2) = 3 * k + 1 := by omega
    calc k * (3 * k + 1) = k * (2 * ((3 * k + 1) / 2)) := by rw [hk2]
      _ = 2 * (k * ((3 * k + 1) / 2)) := by ring

lemma pent_even_sub (k : ℤ) : 0 ≤ k * (3 * k - 1) ∧ 2 ∣ k * (3 * k - 1) := by
  have h := pent_even_pos (-k)
  have heq : (-k) * (3 * (-k) + 1) = k * (3 * k - 1) := by ring
  rwa [heq] at h

lemma pent_le_bound {k : ℤ} {M : ℕ} (h : k * (3 * k + 1) ≤ (2 * M : ℤ)) :
    -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by
  rcases le_or_gt 0 k with hk | hk <;> exact ⟨by nlinarith, by nlinarith⟩

lemma pent_sub_le_bound {k : ℤ} {M : ℕ} (h : k * (3 * k - 1) ≤ (2 * M : ℤ)) :
    -(M : ℤ) ≤ k ∧ k ≤ (M : ℤ) := by
  have h' : (-k) * (3 * (-k) + 1) ≤ (2 * M : ℤ) := by linarith
  have hb := pent_le_bound h'
  omega

lemma fk1_eq_pentSeries : fk 1 = pentSeries := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_fk (by omega) (by omega)]
  norm_num
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 6) (fk_coeff_zero 6)
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 3) (b := 1) (by omega) (by omega) (-1 : PowerSeries ℤ) (-1) (by ring) N
  simp only [RingHom.id_apply] at hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * (fk 6 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) * (fk 6 ^ 2) :=
    congr_arg (· * (fk 6 ^ 2)) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * (fk 6 ^ 2)).coeff d =
      (fk 6 * fk 2).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * fkTrunc 6 N =
        fkTrunc 2 (3 * N) := by
      unfold fkTrunc; rw [← Finset.prod_mul_distrib]
      have hsplit : Finset.Icc 1 (3 * N) =
          (Finset.Icc 1 N).image (fun n => 3 * n - 2) ∪
          ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2
          · right; right; exact ⟨x / 3, ⟨by omega, by omega⟩, by omega⟩
          · left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
          · right; left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hd1 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 2))
          ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
        rcases hx2 with ⟨b, ⟨hb1, _⟩, hb⟩ | ⟨b, ⟨hb1, _⟩, hb⟩ <;> omega
      have hd2 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 1))
          ((Finset.Icc 1 N).image (fun n => 3 * n)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
        obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
        omega
      rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2,
        Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
        Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
        Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      rw [show 3 * (2 * n - 1) + 1 = 2 * (3 * n - 1) by omega,
        show 3 * (2 * n - 1) - 1 = 2 * (3 * n - 2) by omega,
        show 6 * n = 2 * (3 * n) by omega]
      ring
    have hstep1 : ∀ j ≤ d, ((∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * fk 6).coeff j =
        (fk 2).coeff j := by
      intro j hj
      rw [coeff_mul_congr (d := d) (fun _ _ => rfl) (fun i hi => fk_coeff_eq_trunc (k := 6) (N := N) (by omega) (by omega)) j hj,
        hprod_eq]
      exact (fk_coeff_eq_trunc (by omega) (by omega)).symm
    rw [show (∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * (fk 6 ^ 2) =
        ((∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) * fk 6) * fk 6 by ring]
    rw [coeff_mul_congr (d := d) hstep1 (fun _ _ => rfl) d (le_refl d), mul_comm]
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) * (fk 6 ^ 2)).coeff d =
      (fk 6 * substPow 2 pentSeries).coeff d := by
    rw [Finset.sum_mul, map_sum, mul_comm (fk 6)]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3))) * fk 6 ^ 2).coeff d =
        (if ((r : ℤ) - N).natAbs ≤ d then
          (-1 : ℤ) ^ ((r : ℤ) - N).natAbs *
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      have hsign : (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) =
          PowerSeries.C ((-1 : ℤ) ^ ((r : ℤ) - N).natAbs) := by
        split_ifs with hNr
        · have : ((r : ℤ) - N).natAbs = r - N := by omega
          rw [this, map_pow, map_neg, map_one]
        · have : ((r : ℤ) - N).natAbs = N - r := by omega
          rw [this, map_pow, map_neg, map_one]
      rw [hsign, mul_assoc, PowerSeries.coeff_C_mul]
      by_cases habs : ((r : ℤ) - N).natAbs ≤ d
      · rw [ite_eq_left habs]
        congr 1
        have hr1 : d ≤ r := by omega
        have hr2 : r + d ≤ 2 * N := by omega
        have hqb1 : ∀ i ≤ d, (qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6).coeff i = (1 : PowerSeries ℤ).coeff i :=
          qBinom_mul_fk_coeff_eq (a := 6) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) (by omega) (by omega)
        have hqb : ∀ i ≤ d, (qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6 ^ 2).coeff i = (fk 6).coeff i := by
          intro i hi
          rw [show qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6 ^ 2 =
            (qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6) * fk 6 by ring,
            coeff_mul_congr (d := d) hqb1 (fun _ _ => rfl) i hi, one_mul]
        rw [one_mul, mul_assoc, show 2 * 3 = 6 by norm_num]
        exact coeff_mul_congr (d := d) (fun _ _ => rfl) hqb d (le_refl d)
      · rw [ite_eq_right habs]
        have hgt : d < ((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat := by
          have hk : d + 1 ≤ ((r : ℤ) - N).natAbs := by omega
          have h1 : (d + 1 : ℤ) ≤ |((r : ℤ) - N)| := by
            rw [← Int.natCast_natAbs]; exact_mod_cast hk
          rcases abs_cases ((r : ℤ) - N) with ⟨hval, hpos⟩ | ⟨hval, hneg⟩
          · rw [hval] at h1
            have : (d : ℤ) < 3 * ((r : ℤ) - N) ^ 2 + 1 * ((r : ℤ) - N) := by nlinarith
            omega
          · rw [hval] at h1
            have : (d : ℤ) < 3 * ((r : ℤ) - N) ^ 2 + 1 * ((r : ℤ) - N) := by nlinarith
            omega
        rw [mul_assoc, coeff_X_pow_mul_eq_zero_of_lt hgt, mul_zero]
    rw [Finset.sum_congr rfl fun r hr => hterm r hr]
    -- Reindex r = N + k for k in intIcc d
    have hsub : (intIcc d).image (fun k : ℤ => (N + k).toNat) ⊆ Finset.range (2 * N + 1) := by
      intro r hr; simp only [Finset.mem_image, mem_intIcc, Finset.mem_range] at hr ⊢
      obtain ⟨k, ⟨h1, h2⟩, rfl⟩ := hr; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (by
        intro a ha b hb hab
        simp only [Finset.mem_coe, mem_intIcc] at ha hb
        dsimp only at hab
        have hN : N = 2 * d + 2 := rfl
        omega)]
      have hbody : ∀ k ∈ intIcc d,
          (if (((N + k).toNat : ℤ) - N).natAbs ≤ d then
            (-1 : ℤ) ^ (((N + k).toNat : ℤ) - N).natAbs *
              (PowerSeries.X ^ (((3 : ℤ) * (((N + k).toNat : ℤ) - N) ^ 2 +
                (((N + k).toNat : ℤ) - N)).toNat) * fk 6).coeff d
          else 0) =
          (-1 : ℤ) ^ k.natAbs *
            (PowerSeries.X ^ ((k * (3 * k + 1)).toNat) * fk 6).coeff d := by
        intro k hk
        rw [mem_intIcc] at hk
        have hNk0 : (0 : ℤ) ≤ (N : ℤ) + k := by simp only [N]; omega
        have hNk : ((N + k).toNat : ℤ) - N = k := by rw [Int.toNat_of_nonneg hNk0]; ring
        rw [hNk, ite_eq_left (by omega), show (3 : ℤ) * k ^ 2 + k = k * (3 * k + 1) by ring]
      rw [Finset.sum_congr rfl hbody, PowerSeries.coeff_mul]
      -- Expand coeff d (X^e * fk 6) and match with antidiagonal sum
      have hX : ∀ k ∈ intIcc d,
          (-1 : ℤ) ^ k.natAbs * (PowerSeries.X ^ (k * (3 * k + 1)).toNat * fk 6).coeff d =
          ∑ x ∈ Finset.antidiagonal d,
            (if (k * (3 * k + 1)).toNat = x.1 then (-1 : ℤ) ^ k.natAbs else 0) * (fk 6).coeff x.2 := by
        intro k _
        rw [mul_comm (PowerSeries.X ^ _), PowerSeries.coeff_mul_X_pow']
        by_cases hle : (k * (3 * k + 1)).toNat ≤ d
        · rw [ite_eq_left hle]
          let x0 : ℕ × ℕ := ((k * (3 * k + 1)).toNat, d - (k * (3 * k + 1)).toNat)
          have hx0 : x0 ∈ Finset.antidiagonal d := by rw [Finset.mem_antidiagonal]; dsimp [x0]; omega
          rw [Finset.sum_eq_single x0]
          · dsimp [x0]; rw [ite_eq_left rfl]
          · intro x hx hne
            have hxd := Finset.mem_antidiagonal.mp hx
            rw [ite_eq_right (by intro heq; apply hne; dsimp [x0]; ext <;> omega), zero_mul]
          · intro h; exact absurd hx0 h
        · rw [ite_eq_right hle, mul_zero]
          symm; refine Finset.sum_eq_zero fun x hx => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          rw [ite_eq_right (by omega), zero_mul]
      rw [Finset.sum_congr rfl hX, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hxd := Finset.mem_antidiagonal.mp hx
      rw [substPow_coeff]
      by_cases h2 : 2 ∣ x.1
      · obtain ⟨m, hm⟩ := h2
        rw [ite_eq_left ⟨m, hm⟩, hm, show 2 * m / 2 = m by omega, pentSeries_coeff_intIcc]
        have hcongr : ∀ k : ℤ,
            (if (k * (3 * k + 1)).toNat = 2 * m then (-1 : ℤ) ^ k.natAbs else 0) =
            (if k * (3 * k + 1) = (2 * m : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) := by
          intro k
          have hnn : 0 ≤ k * (3 * k + 1) := by rcases le_or_gt 0 k with h | h <;> nlinarith
          by_cases h : k * (3 * k + 1) = (2 * m : ℤ)
          · rw [ite_eq_left (by omega), ite_eq_left h]
          · rw [ite_eq_right (by omega), ite_eq_right h]
        rw [Finset.sum_congr rfl fun k _ => hcongr k]
        symm
        refine Finset.sum_subset (fun k hk => by simp only [mem_intIcc] at hk ⊢; omega) ?_
        intro k hk hnot
        have hne : k * (3 * k + 1) ≠ (2 * m : ℤ) := by
          intro heq; apply hnot; rw [mem_intIcc]
          exact pent_bound heq
        rw [ite_eq_right hne]
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : (k * (3 * k + 1)).toNat ≠ x.1 := by
          intro heq; apply h2
          have hnn : 0 ≤ k * (3 * k + 1) := by
            rcases le_or_gt 0 k with h | h <;> nlinarith
          have hz : k * (3 * k + 1) = (x.1 : ℤ) := by omega
          rcases Int.emod_two_eq_zero_or_one k with h0 | h1
          · set q := k / 2; have hq : k = 2 * q := by omega
            rw [hq] at hz
            have : 2 ∣ (x.1 : ℤ) := ⟨q * (3 * (2 * q) + 1), by linarith⟩
            exact Int.ofNat_dvd.mp this
          · set q := k / 2; have hq : k = 2 * q + 1 := by omega
            rw [hq] at hz
            have : 2 ∣ (x.1 : ℤ) := ⟨(2 * q + 1) * (3 * q + 2), by linarith⟩
            exact Int.ofNat_dvd.mp this
        rw [ite_eq_right hne]
    · intro r hr hnot
      have hrb := Finset.mem_range.mp hr
      rw [ite_eq_right]
      intro habs; apply hnot
      simp only [Finset.mem_image, mem_intIcc]
      refine ⟨(r : ℤ) - N, ⟨by omega, by omega⟩, by omega⟩
  rw [← hlhs, hcoeff, hrhs]


/-! Part 4: Borwein cubic theta functions a(q), S(q), c0(q), c0div3 -/

noncomputable def borweinA : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ intIcc d, ∑ n ∈ intIcc d,
      if m * m + m * n + n * n = (d : ℤ) then (1 : ℤ) else 0

noncomputable def borweinS : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ Finset.Icc 1 d, ∑ n ∈ Finset.range (d + 1),
      if m * m + m * n + n * n = d then (1 : ℤ) else 0

noncomputable def borweinC0 : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ m ∈ intIcc (d + 1), ∑ n ∈ intIcc (d + 1),
      if m * m + m * n + n * n + m + n = (d : ℤ) then (1 : ℤ) else 0

lemma eisen_norm_bound {m n : ℤ} {d : ℕ} (h : m * m + m * n + n * n = (d : ℤ)) :
    -(d : ℤ) ≤ m ∧ m ≤ (d : ℤ) ∧ -(d : ℤ) ≤ n ∧ n ≤ (d : ℤ) := by
  have h1 : 3 * m * m ≤ 4 * (d : ℤ) := by nlinarith [sq_nonneg (m + 2 * n)]
  have h2 : 3 * n * n ≤ 4 * (d : ℤ) := by nlinarith [sq_nonneg (2 * m + n)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.cast_zero, mul_zero] at h1 h2
    have hm0 : m = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg m])
    have hn0 : n = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg n])
    omega
  · refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma c0_norm_nonneg (m n : ℤ) : 0 ≤ m * m + m * n + n * n + m + n := by
  have h : 12 * (m * m + m * n + n * n + m + n) + 4 =
      3 * (2 * m + n + 1) ^ 2 + (3 * n + 1) ^ 2 := by ring
  nlinarith [sq_nonneg (2 * m + n + 1), sq_nonneg (3 * n + 1)]

lemma c0_norm_bound {m n : ℤ} {d : ℕ} (h : m * m + m * n + n * n + m + n = (d : ℤ)) :
    -((d + 1 : ℕ) : ℤ) ≤ m ∧ m ≤ ((d + 1 : ℕ) : ℤ) ∧
    -((d + 1 : ℕ) : ℤ) ≤ n ∧ n ≤ ((d + 1 : ℕ) : ℤ) := by
  have h1 : 3 * (2 * m + n + 1) ^ 2 + (3 * n + 1) ^ 2 = 12 * (d : ℤ) + 4 := by linarith
  have h2 : 3 * (2 * n + m + 1) ^ 2 + (3 * m + 1) ^ 2 = 12 * (d : ℤ) + 4 := by linarith
  have hn : (3 * n + 1) ^ 2 ≤ 12 * (d : ℤ) + 4 := by nlinarith [sq_nonneg (2 * m + n + 1)]
  have hm : (3 * m + 1) ^ 2 ≤ 12 * (d : ℤ) + 4 := by nlinarith [sq_nonneg (2 * n + m + 1)]
  push_cast
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma borweinA_eq_one_add_six_S : borweinA = 1 + 6 * borweinS := by
  ext d
  rw [map_add, show (6 : PowerSeries ℤ) * borweinS = PowerSeries.C 6 * borweinS by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_one]
  unfold borweinA borweinS
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_product', ← Finset.sum_product']
  let F := ((intIcc d) ×ˢ (intIcc d)).filter (fun mn : ℤ × ℤ => mn.1 * mn.1 + mn.1 * mn.2 + mn.2 * mn.2 = (d : ℤ))
  have hL : (∑ x ∈ intIcc d ×ˢ intIcc d,
      if x.1 * x.1 + x.1 * x.2 + x.2 * x.2 = (d : ℤ) then (1 : ℤ) else 0) = ∑ _x ∈ F, (1 : ℤ) := by
    rw [← Finset.sum_filter]
  let G := (Finset.Icc 1 d ×ˢ Finset.range (d + 1)).filter (fun mn : ℕ × ℕ => mn.1 * mn.1 + mn.1 * mn.2 + mn.2 * mn.2 = d)
  have hR : (∑ x ∈ Finset.Icc 1 d ×ˢ Finset.range (d + 1),
      if x.1 * x.1 + x.1 * x.2 + x.2 * x.2 = d then (1 : ℤ) else 0) = ∑ _x ∈ G, (1 : ℤ) := by
    rw [← Finset.sum_filter]
  rw [hL, hR]
  rcases d with _ | d
  · -- d = 0: only (0, 0) in F, G is empty
    have hF : F = {(0, 0)} := by
      ext ⟨m, n⟩; simp only [F, Finset.mem_filter, Finset.mem_product, mem_intIcc, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, h⟩
        simp only [Nat.cast_zero] at h
        have hm0 : m = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg (m + 2 * n), mul_self_nonneg m])
        have hn0 : n = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg (2 * m + n), mul_self_nonneg n])
        exact ⟨hm0, hn0⟩
      · rintro ⟨rfl, rfl⟩; simp
    have hG : G = ∅ := by
      ext ⟨m, n⟩; simp [G]
    rw [hF, hG]; simp
  · -- d + 1 >= 1: partition F into 6 disjoint copies of G via Eisenstein rotation
    rw [ite_eq_right (Nat.succ_ne_zero d), zero_add]
    let rot : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1 + p.2)
    let emb : ℕ × ℕ → ℤ × ℤ := fun p => ((p.1 : ℤ), (p.2 : ℤ))
    let f0 : ℕ × ℕ → ℤ × ℤ := fun p => emb p
    let f1 : ℕ × ℕ → ℤ × ℤ := fun p => rot (f0 p)
    let f2 : ℕ × ℕ → ℤ × ℤ := fun p => rot (f1 p)
    let f3 : ℕ × ℕ → ℤ × ℤ := fun p => rot (f2 p)
    let f4 : ℕ × ℕ → ℤ × ℤ := fun p => rot (f3 p)
    let f5 : ℕ × ℕ → ℤ × ℤ := fun p => rot (f4 p)
    have hrot_norm : ∀ p : ℤ × ℤ, (rot p).1 * (rot p).1 + (rot p).1 * (rot p).2 + (rot p).2 * (rot p).2 =
        p.1 * p.1 + p.1 * p.2 + p.2 * p.2 := fun p => by dsimp [rot]; ring
    have hmem : ∀ f : ℕ × ℕ → ℤ × ℤ,
        (∀ p ∈ G, (f p).1 * (f p).1 + (f p).1 * (f p).2 + (f p).2 * (f p).2 = ((d + 1 : ℕ) : ℤ)) →
        G.image f ⊆ F := by
      intro f hf x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hn := hf p hp
      have hb := eisen_norm_bound hn
      simp only [F, Finset.mem_filter, Finset.mem_product, mem_intIcc]
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hn⟩
    have hf0_n : ∀ p ∈ G, (f0 p).1 * (f0 p).1 + (f0 p).1 * (f0 p).2 + (f0 p).2 * (f0 p).2 = ((d + 1 : ℕ) : ℤ) := by
      intro p hp; simp only [G, Finset.mem_filter] at hp; dsimp [f0, emb]; exact_mod_cast hp.2
    have hF_eq : F = G.image f0 ∪ (G.image f1 ∪ (G.image f2 ∪ (G.image f3 ∪ (G.image f4 ∪ G.image f5)))) := by
      apply Finset.Subset.antisymm
      · intro ⟨m, n⟩ hmn
        simp only [F, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hmn
        have hne : ¬ (m = 0 ∧ n = 0) := by rintro ⟨rfl, rfl⟩; have := hmn.2; omega
        have hmk : ∀ (a b : ℤ), 1 ≤ a → 0 ≤ b → a * a + a * b + b * b = ((d + 1 : ℕ) : ℤ) →
            (a.toNat, b.toNat) ∈ G := by
          intro a b ha hb hnorm
          simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          have hba := eisen_norm_bound hnorm
          refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
          have hcast : (((a.toNat * a.toNat + a.toNat * b.toNat + b.toNat * b.toNat : ℕ)) : ℤ) = ((d + 1 : ℕ) : ℤ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
              Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg hb]; exact hnorm
          exact Int.ofNat.inj hcast
        simp only [Finset.mem_union, Finset.mem_image]
        by_cases c0 : 1 ≤ m ∧ 0 ≤ n
        · left; refine ⟨(m.toNat, n.toNat), hmk m n c0.1 c0.2 hmn.2, ?_⟩
          dsimp [f0, emb]; ext <;> omega
        · by_cases c1 : m ≤ 0 ∧ 1 ≤ m + n
          · right; left; refine ⟨((m + n).toNat, (-m).toNat), hmk (m + n) (-m) c1.2 (by omega) (by linarith [hmn.2]), ?_⟩
            dsimp [f1, f0, rot, emb]; ext <;> omega
          · by_cases c2 : 1 ≤ n ∧ m + n ≤ 0
            · right; right; left
              refine ⟨(n.toNat, (-(m + n)).toNat), hmk n (-(m + n)) c2.1 (by omega) (by linarith [hmn.2]), ?_⟩
              dsimp [f2, f1, f0, rot, emb]; ext <;> omega
            · by_cases c3 : m ≤ -1 ∧ n ≤ 0
              · right; right; right; left
                refine ⟨((-m).toNat, (-n).toNat), hmk (-m) (-n) (by omega) (by omega) (by linarith [hmn.2]), ?_⟩
                dsimp [f3, f2, f1, f0, rot, emb]; ext <;> omega
              · by_cases c4 : 0 ≤ m ∧ m + n ≤ -1
                · right; right; right; right; left
                  refine ⟨((-(m + n)).toNat, m.toNat), hmk (-(m + n)) m (by omega) c4.1 (by linarith [hmn.2]), ?_⟩
                  dsimp [f4, f3, f2, f1, f0, rot, emb]; ext <;> omega
                · right; right; right; right; right
                  have c5 : n ≤ -1 ∧ 0 ≤ m + n := by omega
                  refine ⟨((-n).toNat, (m + n).toNat), hmk (-n) (m + n) (by omega) c5.2 (by linarith [hmn.2]), ?_⟩
                  dsimp [f5, f4, f3, f2, f1, f0, rot, emb]; ext <;> omega
      · refine Finset.union_subset (hmem f0 hf0_n) (Finset.union_subset ?_ (Finset.union_subset ?_ (Finset.union_subset ?_ (Finset.union_subset ?_ ?_))))
        · exact hmem f1 (fun p hp => by rw [hrot_norm]; exact hf0_n p hp)
        · exact hmem f2 (fun p hp => by rw [hrot_norm, hrot_norm]; exact hf0_n p hp)
        · exact hmem f3 (fun p hp => by rw [hrot_norm, hrot_norm, hrot_norm]; exact hf0_n p hp)
        · exact hmem f4 (fun p hp => by rw [hrot_norm, hrot_norm, hrot_norm, hrot_norm]; exact hf0_n p hp)
        · exact hmem f5 (fun p hp => by rw [hrot_norm, hrot_norm, hrot_norm, hrot_norm, hrot_norm]; exact hf0_n p hp)
    have hcard_eq : ∀ f : ℕ × ℕ → ℤ × ℤ, Function.Injective f → (∑ _x ∈ G.image f, (1 : ℤ)) = ∑ _x ∈ G, (1 : ℤ) := by
      intro f hf; rw [Finset.sum_image (fun a _ b _ h => hf h)]
    have hinj0 : Function.Injective f0 := by intro a b h; dsimp [f0, emb] at h; have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; ext <;> omega
    have hinj_rot : Function.Injective rot := by
      intro a b h; dsimp [rot] at h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h
      ext <;> omega
    have hdisj : ∀ (s t : Finset (ℤ × ℤ)),
        (∀ x ∈ s, ∀ y ∈ t, x ≠ y) → Disjoint s t := by
      intro s t h; rw [Finset.disjoint_left]; intro x hx hy; exact h x hx x hy rfl
    have hr0 : ∀ x ∈ G.image f0, 1 ≤ x.1 ∧ 0 ≤ x.2 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f0, emb]; omega
    have hr1 : ∀ x ∈ G.image f1, x.1 ≤ 0 ∧ 1 ≤ x.1 + x.2 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f1, f0, rot, emb]; omega
    have hr2 : ∀ x ∈ G.image f2, 1 ≤ x.2 ∧ x.1 + x.2 ≤ 0 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f2, f1, f0, rot, emb]; omega
    have hr3 : ∀ x ∈ G.image f3, x.1 ≤ -1 ∧ x.2 ≤ 0 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f3, f2, f1, f0, rot, emb]; omega
    have hr4 : ∀ x ∈ G.image f4, 0 ≤ x.1 ∧ x.1 + x.2 ≤ -1 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f4, f3, f2, f1, f0, rot, emb]; omega
    have hr5 : ∀ x ∈ G.image f5, x.2 ≤ -1 ∧ 0 ≤ x.1 + x.2 := by
      intro x hx; simp only [Finset.mem_image, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      obtain ⟨p, ⟨⟨⟨h1, _⟩, _⟩, _⟩, rfl⟩ := hx; dsimp [f5, f4, f3, f2, f1, f0, rot, emb]; omega
    rw [hF_eq, Finset.sum_union (hdisj _ _ (by
        intro x hx y hy heq; subst heq; have h0 := hr0 x hx
        simp only [Finset.mem_union] at hy
        rcases hy with h | h | h | h | h
        · have := hr1 x h; omega
        · have := hr2 x h; omega
        · have := hr3 x h; omega
        · have := hr4 x h; omega
        · have := hr5 x h; omega)),
      Finset.sum_union (hdisj _ _ (by
        intro x hx y hy heq; subst heq; have h1 := hr1 x hx
        simp only [Finset.mem_union] at hy
        rcases hy with h | h | h | h
        · have := hr2 x h; omega
        · have := hr3 x h; omega
        · have := hr4 x h; omega
        · have := hr5 x h; omega)),
      Finset.sum_union (hdisj _ _ (by
        intro x hx y hy heq; subst heq; have h2 := hr2 x hx
        simp only [Finset.mem_union] at hy
        rcases hy with h | h | h
        · have := hr3 x h; omega
        · have := hr4 x h; omega
        · have := hr5 x h; omega)),
      Finset.sum_union (hdisj _ _ (by
        intro x hx y hy heq; subst heq; have h3 := hr3 x hx
        simp only [Finset.mem_union] at hy
        rcases hy with h | h
        · have := hr4 x h; omega
        · have := hr5 x h; omega)),
      Finset.sum_union (hdisj _ _ (by
        intro x hx y hy heq; subst heq; have h4 := hr4 x hx; have h5 := hr5 x hy; omega))]
    rw [hcard_eq f0 hinj0,
      hcard_eq f1 (hinj_rot.comp hinj0),
      hcard_eq f2 (hinj_rot.comp (hinj_rot.comp hinj0)),
      hcard_eq f3 (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp hinj0))),
      hcard_eq f4 (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp hinj0)))),
      hcard_eq f5 (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp (hinj_rot.comp hinj0)))))]
    ring

lemma pentSeries_cube_coeff (n : ℕ) :
    (pentSeries ^ 3).coeff n =
      ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
        if m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * n : ℤ)
        then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0 := by
  have h1 : ∀ a b c : ℕ, a + b + c = n →
      pentSeries.coeff a * pentSeries.coeff b * pentSeries.coeff c =
      ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
        if m * (3 * m + 1) = (2 * a : ℤ) ∧ r * (3 * r + 1) = (2 * b : ℤ) ∧ p * (3 * p + 1) = (2 * c : ℤ)
        then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0 := by
    intro a b c habc
    have hsub : ∀ t ≤ n, pentSeries.coeff t =
        ∑ k ∈ intIcc n, if k * (3 * k + 1) = (2 * t : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
      intro t ht; rw [pentSeries_coeff_intIcc]
      refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
      intro x _ hnot
      rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; exact pent_bound heq)]
    rw [hsub a (by omega), hsub b (by omega), hsub c (by omega), Finset.sum_mul]
    have hstep : ∀ x : ℤ, (x * ∑ k ∈ intIcc n, if k * (3 * k + 1) = (2 * b : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) *
        (∑ k ∈ intIcc n, if k * (3 * k + 1) = (2 * c : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
          x * (if r * (3 * r + 1) = (2 * b : ℤ) then (-1 : ℤ) ^ r.natAbs else 0) *
          (if p * (3 * p + 1) = (2 * c : ℤ) then (-1 : ℤ) ^ p.natAbs else 0) := by
      intro x
      rw [Finset.mul_sum (s := intIcc n) (a := x), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hstep]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases hm : m * (3 * m + 1) = (2 * a : ℤ) <;>
      by_cases hr : r * (3 * r + 1) = (2 * b : ℤ) <;>
      by_cases hp : p * (3 * p + 1) = (2 * c : ℤ) <;>
      simp [hm, hr, hp, pow_add, mul_assoc]
  rw [show pentSeries ^ 3 = pentSeries * pentSeries * pentSeries by ring,
    PowerSeries.coeff_mul]
  have hL : ∑ x ∈ Finset.antidiagonal n, (pentSeries * pentSeries).coeff x.1 * pentSeries.coeff x.2 =
      ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.1,
        pentSeries.coeff y.1 * pentSeries.coeff y.2 * pentSeries.coeff x.2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
  rw [hL]
  calc ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.1,
        pentSeries.coeff y.1 * pentSeries.coeff y.2 * pentSeries.coeff x.2
      = ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.1,
          ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
            if m * (3 * m + 1) = (2 * y.1 : ℤ) ∧ r * (3 * r + 1) = (2 * y.2 : ℤ) ∧ p * (3 * p + 1) = (2 * x.2 : ℤ)
            then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0 := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hx' := Finset.mem_antidiagonal.mp hx
        have hy' := Finset.mem_antidiagonal.mp hy
        exact h1 y.1 y.2 x.2 (by omega)
    _ = ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
          ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.1,
            if m * (3 * m + 1) = (2 * y.1 : ℤ) ∧ r * (3 * r + 1) = (2 * y.2 : ℤ) ∧ p * (3 * p + 1) = (2 * x.2 : ℤ)
            then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0 := by
        trans (∑ x ∈ Finset.antidiagonal n, ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
          ∑ y ∈ Finset.antidiagonal x.1,
            if m * (3 * m + 1) = (2 * y.1 : ℤ) ∧ r * (3 * r + 1) = (2 * y.2 : ℤ) ∧ p * (3 * p + 1) = (2 * x.2 : ℤ)
            then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0)
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ m ∈ intIcc n, ∑ r ∈ intIcc n, ∑ p ∈ intIcc n,
          if m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * n : ℤ)
          then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0 := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
        have hev := pent_even_pos
        by_cases hsum : m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * n : ℤ)
        · rw [ite_eq_left hsum]
          have hm := hev m; have hr := hev r; have hp := hev p
          let a0 := (m * (3 * m + 1) / 2).toNat
          let b0 := (r * (3 * r + 1) / 2).toNat
          let c0 := (p * (3 * p + 1) / 2).toNat
          have ha0 : (2 * a0 : ℤ) = m * (3 * m + 1) := by omega
          have hb0 : (2 * b0 : ℤ) = r * (3 * r + 1) := by omega
          have hc0 : (2 * c0 : ℤ) = p * (3 * p + 1) := by omega
          have htot : a0 + b0 + c0 = n := by omega
          have hx0 : (a0 + b0, c0) ∈ Finset.antidiagonal n := by rw [Finset.mem_antidiagonal]; omega
          have hy0 : (a0, b0) ∈ Finset.antidiagonal (a0 + b0) := by rw [Finset.mem_antidiagonal]
          rw [Finset.sum_eq_single (a0 + b0, c0)]
          · rw [Finset.sum_eq_single (a0, b0)]
            · rw [ite_eq_left ⟨ha0.symm, hb0.symm, hc0.symm⟩]
            · intro y hy hne
              rw [ite_eq_right]; rintro ⟨h1, h2, _⟩; apply hne; ext <;> omega
            · intro h; exact absurd hy0 h
          · intro x hx hne
            have hxd := Finset.mem_antidiagonal.mp hx
            refine Finset.sum_eq_zero fun y hy => ?_
            have hyd := Finset.mem_antidiagonal.mp hy
            rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; apply hne; ext <;> omega
          · intro h; exact absurd hx0 h
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          have hyd := Finset.mem_antidiagonal.mp hy
          rw [ite_eq_right]; rintro ⟨h1, h2, h3⟩; apply hsum; omega


lemma neg_one_pow_natAbs_eq_of_mod2 {a b : ℤ} (h : (a - b) % 2 = 0) :
    (-1 : ℤ) ^ a.natAbs = (-1 : ℤ) ^ b.natAbs := by
  have hpar : ∀ x : ℤ, (-1 : ℤ) ^ x.natAbs = if x % 2 = 0 then 1 else -1 := by
    intro x
    rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
    · rw [ite_eq_left hx0]
      have h2 : 2 ∣ x.natAbs := by
        have : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx0
        exact Int.ofNat_dvd_left.mp this
      obtain ⟨t, ht⟩ := h2; rw [ht, pow_mul]; norm_num
    · rw [ite_eq_right (by omega)]
      have hnot : ¬ (2 ∣ x.natAbs) := by
        intro h2; have : (2 : ℤ) ∣ x := Int.ofNat_dvd_left.mpr h2
        omega
      rcases Nat.even_or_odd x.natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
      · exfalso; exact hnot ⟨t, by omega⟩
      · rw [ht, pow_succ, pow_mul]; norm_num
  rw [hpar a, hpar b]
  have hab : a % 2 = b % 2 := by omega
  rw [hab]

lemma neg_one_pow_natAbs_eq_ite (x : ℤ) :
    (-1 : ℤ) ^ x.natAbs = if x % 2 = 0 then 1 else -1 := by
  rcases Int.emod_two_eq_zero_or_one x with hx0 | hx1
  · rw [ite_eq_left hx0]
    obtain ⟨t, ht⟩ := Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hx0)
    rw [ht, pow_mul]; norm_num
  · rw [ite_eq_right (by omega)]
    rcases Nat.even_or_odd x.natAbs with ⟨t, ht⟩ | ⟨t, ht⟩
    · exfalso; have : (2 : ℤ) ∣ x := Int.ofNat_dvd_left.mpr ⟨t, by omega⟩; omega
    · rw [ht, pow_succ, pow_mul]; norm_num

lemma neg_one_pow_natAbs_add (a b : ℤ) :
    (-1 : ℤ) ^ a.natAbs * (-1 : ℤ) ^ b.natAbs = (-1 : ℤ) ^ (a + b).natAbs := by
  rw [neg_one_pow_natAbs_eq_ite a, neg_one_pow_natAbs_eq_ite b, neg_one_pow_natAbs_eq_ite (a + b)]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb, Int.add_emod]

lemma borweinA_mul_pentSeries_coeff (d : ℕ) :
    (borweinA * pentSeries).coeff d =
      ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d,
        if 2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ)
        then (-1 : ℤ) ^ k.natAbs else 0 := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ a b : ℕ, a + b = d →
      borweinA.coeff a * pentSeries.coeff b =
      ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d,
        if u * u + u * v + v * v = (a : ℤ) ∧ k * (3 * k + 1) = (2 * b : ℤ)
        then (-1 : ℤ) ^ k.natAbs else 0 := by
    intro a b hab
    have had : a ≤ d := by omega
    have ha : borweinA.coeff a = ∑ u ∈ intIcc d, ∑ v ∈ intIcc d,
        if u * u + u * v + v * v = (a : ℤ) then (1 : ℤ) else 0 := by
      unfold borweinA; rw [PowerSeries.coeff_mk]
      trans (∑ u ∈ intIcc d, ∑ v ∈ intIcc a, if u * u + u * v + v * v = (a : ℤ) then (1 : ℤ) else 0)
      · refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro u _ hnot
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; have hb := eisen_norm_bound heq; omega)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro v _ hnot
        rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; have hb := eisen_norm_bound heq; omega)]
    have hb : pentSeries.coeff b = ∑ k ∈ intIcc d,
        if k * (3 * k + 1) = (2 * b : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
      rw [pentSeries_coeff_intIcc]
      refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
      intro k _ hnot
      rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; exact pent_bound heq)]
    rw [ha, hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hu : u * u + u * v + v * v = (a : ℤ) <;>
      by_cases hk : k * (3 * k + 1) = (2 * b : ℤ) <;> simp [hu, hk]
  calc ∑ x ∈ Finset.antidiagonal d, borweinA.coeff x.1 * pentSeries.coeff x.2
      = ∑ x ∈ Finset.antidiagonal d, ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d,
          if u * u + u * v + v * v = (x.1 : ℤ) ∧ k * (3 * k + 1) = (2 * x.2 : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 :=
        Finset.sum_congr rfl fun x hx => h1 x.1 x.2 (Finset.mem_antidiagonal.mp hx)
    _ = ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d, ∑ x ∈ Finset.antidiagonal d,
          if u * u + u * v + v * v = (x.1 : ℤ) ∧ k * (3 * k + 1) = (2 * x.2 : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d,
          if 2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hsum : 2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ)
        · rw [ite_eq_left hsum]
          have huv : 0 ≤ u * u + u * v + v * v := by nlinarith [sq_nonneg (2 * u + v)]
          have ⟨hk0, hk2⟩ := pent_even_pos k
          let a0 := (u * u + u * v + v * v).toNat
          let b0 := (k * (3 * k + 1) / 2).toNat
          have ha0 : (a0 : ℤ) = u * u + u * v + v * v := by omega
          have hb0 : (2 * b0 : ℤ) = k * (3 * k + 1) := by omega
          have hx0 : (a0, b0) ∈ Finset.antidiagonal d := by rw [Finset.mem_antidiagonal]; omega
          rw [Finset.sum_eq_single (a0, b0)]
          · rw [ite_eq_left ⟨ha0.symm, hb0.symm⟩]
          · intro x _ hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne; ext <;> omega
          · intro h; exact absurd hx0 h
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega

private lemma borweinA_surj_helper {m r p : ℤ} {d : ℕ}
    (heq : m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * ((3 * d : ℕ) : ℤ))) :
    ∃ u v k : ℤ,
      (-(d : ℤ) ≤ u ∧ u ≤ (d : ℤ)) ∧
      (-(d : ℤ) ≤ v ∧ v ≤ (d : ℤ)) ∧
      (-(d : ℤ) ≤ k ∧ k ≤ (d : ℤ)) ∧
      2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ) ∧
      k + u = m ∧ k + v = r ∧ k - u - v = p := by
  push_cast at heq
  have h3 : (m + r + p) % 3 = 0 := by
    have : 3 * (m * m + r * r + p * p) + (m + r + p) = 6 * (d : ℤ) := by linarith
    omega
  let k := (m + r + p) / 3
  have hk_eq : 3 * k = m + r + p := by omega
  let u := m - k
  let v := r - k
  have hp_eq : p = k - u - v := by omega
  have hquad : 2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ) := by
    have h1 : m = k + u := by omega
    have h2 : r = k + v := by omega
    rw [h1, h2, hp_eq] at heq; linarith
  have huv_nn : 0 ≤ u * u + u * v + v * v := by nlinarith [sq_nonneg (2 * u + v)]
  have hk_nn := (pent_even_pos k).1
  have huv_le : u * u + u * v + v * v ≤ (d : ℤ) := by linarith
  have hk_le : k * (3 * k + 1) ≤ (2 * d : ℤ) := by linarith
  have hu_b : -(d : ℤ) ≤ u ∧ u ≤ (d : ℤ) := by
    have h1 : 3 * u * u ≤ 4 * (d : ℤ) := by nlinarith [sq_nonneg (u + 2 * v)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, mul_zero] at h1
      have : u = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg u]); omega
    · exact ⟨by nlinarith, by nlinarith⟩
  have hv_b : -(d : ℤ) ≤ v ∧ v ≤ (d : ℤ) := by
    have h1 : 3 * v * v ≤ 4 * (d : ℤ) := by nlinarith [sq_nonneg (2 * u + v)]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.cast_zero, mul_zero] at h1
      have : v = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg v]); omega
    · exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨u, v, k, hu_b, hv_b, pent_le_bound hk_le, hquad, by omega, by omega, by omega⟩

lemma borweinA_mul_fk1 : borweinA * fk 1 = extract3 0 jacobiCube := by
  rw [fk1_eq_pentSeries, ← fk1_cube_eq_jacobiCube, fk1_eq_pentSeries]
  ext d
  rw [extract3_coeff, add_zero, pentSeries_cube_coeff, borweinA_mul_pentSeries_coeff]
  let B1 := (intIcc d ×ˢ intIcc d) ×ˢ intIcc d
  let B2 := (intIcc (3 * d) ×ˢ intIcc (3 * d)) ×ˢ intIcc (3 * d)
  let S1 := B1.filter (fun t : (ℤ × ℤ) × ℤ =>
    2 * (t.1.1 * t.1.1 + t.1.1 * t.1.2 + t.1.2 * t.1.2) + t.2 * (3 * t.2 + 1) = (2 * d : ℤ))
  let S2 := B2.filter (fun t : (ℤ × ℤ) × ℤ =>
    t.1.1 * (3 * t.1.1 + 1) + t.1.2 * (3 * t.1.2 + 1) + t.2 * (3 * t.2 + 1) = (2 * ((3 * d : ℕ) : ℤ)))
  have hL : (∑ u ∈ intIcc d, ∑ v ∈ intIcc d, ∑ k ∈ intIcc d,
      if 2 * (u * u + u * v + v * v) + k * (3 * k + 1) = (2 * d : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
      ∑ t ∈ S1, (-1 : ℤ) ^ t.2.natAbs := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
  have hR : (∑ m ∈ intIcc (3 * d), ∑ r ∈ intIcc (3 * d), ∑ p ∈ intIcc (3 * d),
      if m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * ((3 * d : ℕ) : ℤ))
      then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0) =
      ∑ t ∈ S2, (-1 : ℤ) ^ (t.1.1.natAbs + t.1.2.natAbs + t.2.natAbs) := by
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun t _ => ((t.2 + t.1.1, t.2 + t.1.2), t.2 - t.1.1 - t.1.2)) ?_ ?_ ?_ ?_
  · intro ⟨⟨u, v⟩, k⟩ ht
    simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at ht ⊢
    obtain ⟨⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, ⟨hk1, hk2⟩⟩, heq⟩ := ht
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    push_cast; linarith
  · intro ⟨⟨u1, v1⟩, k1⟩ _ ⟨⟨u2, v2⟩, k2⟩ _ heq
    have h1 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq
    have h2 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq
    have h3 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.2) heq
    dsimp at h1 h2 h3
    ext <;> dsimp <;> omega
  · intro ⟨⟨m, r⟩, p⟩ ht
    simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at ht ⊢
    obtain ⟨u, v, k, hu_b, hv_b, hk_b, hquad, hm, hr, hp⟩ := borweinA_surj_helper ht.2
    exact ⟨((u, v), k), ⟨⟨⟨hu_b, hv_b⟩, hk_b⟩, hquad⟩, by ext <;> dsimp <;> omega⟩
  · intro ⟨⟨u, v⟩, k⟩ _
    dsimp
    rw [pow_add, pow_add, neg_one_pow_natAbs_add, neg_one_pow_natAbs_add]
    exact (neg_one_pow_natAbs_eq_of_mod2 (by omega)).symm

lemma borweinC0_mul_pentSeries_coeff (d : ℕ) :
    (borweinC0 * pentSeries).coeff d =
      ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d,
        if 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ)
        then (-1 : ℤ) ^ k.natAbs else 0 := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ a b : ℕ, a + b = d →
      borweinC0.coeff a * pentSeries.coeff b =
      ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d,
        if u * u + u * v + v * v + u + v = (a : ℤ) ∧ k * (3 * k - 1) = (2 * b : ℤ)
        then (-1 : ℤ) ^ k.natAbs else 0 := by
    intro a b hab
    have had : a ≤ d := by omega
    have ha : borweinC0.coeff a = ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1),
        if u * u + u * v + v * v + u + v = (a : ℤ) then (1 : ℤ) else 0 := by
      unfold borweinC0; rw [PowerSeries.coeff_mk]
      trans (∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (a + 1),
          if u * u + u * v + v * v + u + v = (a : ℤ) then (1 : ℤ) else 0)
      · refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro u _ hnot
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; have hb := c0_norm_bound heq; omega)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro v _ hnot
        rw [ite_eq_right (by intro heq; apply hnot; rw [mem_intIcc]; have hb := c0_norm_bound heq; omega)]
    have hb : pentSeries.coeff b = ∑ k ∈ intIcc d,
        if k * (3 * k - 1) = (2 * b : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
      rw [pentSeries_coeff_intIcc]
      trans (∑ k ∈ intIcc b, if (-k) * (3 * (-k) + 1) = (2 * b : ℤ) then (-1 : ℤ) ^ (-k).natAbs else 0)
      · refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_intIcc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro k hk; exact ⟨-k, by simp only [mem_intIcc] at hk ⊢; omega, by omega⟩
        · intro k _; simp
      · have hrew : ∀ k : ℤ, (-k) * (3 * (-k) + 1) = k * (3 * k - 1) := fun k => by ring
        simp only [hrew, Int.natAbs_neg]
        refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) ?_
        intro k _ hnot
        rw [ite_eq_right (by
          intro heq; apply hnot; rw [mem_intIcc]
          have hpb := pent_bound (k := -k) (d := b) (by linarith)
          omega)]
    rw [ha, hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hu : u * u + u * v + v * v + u + v = (a : ℤ) <;>
      by_cases hk : k * (3 * k - 1) = (2 * b : ℤ) <;> simp [hu, hk]
  calc ∑ x ∈ Finset.antidiagonal d, borweinC0.coeff x.1 * pentSeries.coeff x.2
      = ∑ x ∈ Finset.antidiagonal d, ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d,
          if u * u + u * v + v * v + u + v = (x.1 : ℤ) ∧ k * (3 * k - 1) = (2 * x.2 : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 :=
        Finset.sum_congr rfl fun x hx => h1 x.1 x.2 (Finset.mem_antidiagonal.mp hx)
    _ = ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d, ∑ x ∈ Finset.antidiagonal d,
          if u * u + u * v + v * v + u + v = (x.1 : ℤ) ∧ k * (3 * k - 1) = (2 * x.2 : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d,
          if 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ)
          then (-1 : ℤ) ^ k.natAbs else 0 := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hsum : 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ)
        · rw [ite_eq_left hsum]
          have huv := c0_norm_nonneg u v
          have ⟨hk0, hk2⟩ := pent_even_sub k
          let a0 := (u * u + u * v + v * v + u + v).toNat
          let b0 := (k * (3 * k - 1) / 2).toNat
          have ha0 : (a0 : ℤ) = u * u + u * v + v * v + u + v := by omega
          have hb0 : (2 * b0 : ℤ) = k * (3 * k - 1) := by omega
          have hx0 : (a0, b0) ∈ Finset.antidiagonal d := by rw [Finset.mem_antidiagonal]; omega
          rw [Finset.sum_eq_single (a0, b0)]
          · rw [ite_eq_left ⟨ha0.symm, hb0.symm⟩]
          · intro x _ hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne; ext <;> omega
          · intro h; exact absurd hx0 h
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega

lemma extract3_1_fk1_cube : extract3 1 (fk 1 ^ 3) = -3 * fk 3 ^ 3 := by
  rw [fk1_cube_eq_jacobiCube, jacobiCube_dissect]
  ext d
  rw [extract3_coeff, map_sub, substPow_coeff, ite_eq_right (by omega : ¬ 3 ∣ (3 * d + 1)), zero_sub,
    show (3 : PowerSeries ℤ) * PowerSeries.X * substPow 9 jacobiCube =
      PowerSeries.C 3 * (substPow 9 jacobiCube * PowerSeries.X ^ 1) by simp; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', ite_eq_left (by omega),
    show 3 * d + 1 - 1 = 3 * d by omega,
    show (-3 : PowerSeries ℤ) * fk 3 ^ 3 = -(PowerSeries.C 3 * fk 3 ^ 3) by simp,
    map_neg, PowerSeries.coeff_C_mul]
  congr 2
  rw [← fk1_cube_eq_jacobiCube, substPow_pow (by omega), substPow_fk (by omega) (by omega),
    show 9 * 1 = 3 * 3 by norm_num, ← substPow_fk (k := 3) (a := 3) (by omega) (by omega),
    ← substPow_pow (by omega), substPow_coeff_mul (by omega)]

private lemma borweinC0_fwd_helper {u v k : ℤ} {d : ℕ}
    (heq : 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ)) :
    (-((3 * d + 1 : ℕ) : ℤ) ≤ k + u ∧ k + u ≤ ((3 * d + 1 : ℕ) : ℤ)) ∧
    (-((3 * d + 1 : ℕ) : ℤ) ≤ k + v ∧ k + v ≤ ((3 * d + 1 : ℕ) : ℤ)) ∧
    (-((3 * d + 1 : ℕ) : ℤ) ≤ k - 1 - u - v ∧ k - 1 - u - v ≤ ((3 * d + 1 : ℕ) : ℤ)) ∧
    (k + u) * (3 * (k + u) + 1) + (k + v) * (3 * (k + v) + 1) +
    (k - 1 - u - v) * (3 * (k - 1 - u - v) + 1) = (2 * ((3 * d + 1 : ℕ) : ℤ)) := by
  have hquad : (k + u) * (3 * (k + u) + 1) + (k + v) * (3 * (k + v) + 1) +
      (k - 1 - u - v) * (3 * (k - 1 - u - v) + 1) = (2 * ((3 * d + 1 : ℕ) : ℤ)) := by
    push_cast; linarith
  have hnn_u := (pent_even_pos (k + u)).1
  have hnn_v := (pent_even_pos (k + v)).1
  have hnn_w := (pent_even_pos (k - 1 - u - v)).1
  exact ⟨pent_le_bound (by linarith), pent_le_bound (by linarith), pent_le_bound (by linarith), hquad⟩

private lemma borweinC0_surj_helper {m r p : ℤ} {d : ℕ}
    (heq : m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * ((3 * d + 1 : ℕ) : ℤ))) :
    ∃ u v k : ℤ,
      (-((d + 1 : ℕ) : ℤ) ≤ u ∧ u ≤ ((d + 1 : ℕ) : ℤ)) ∧
      (-((d + 1 : ℕ) : ℤ) ≤ v ∧ v ≤ ((d + 1 : ℕ) : ℤ)) ∧
      (-(d : ℤ) ≤ k ∧ k ≤ (d : ℤ)) ∧
      2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ) ∧
      k + u = m ∧ k + v = r ∧ k - 1 - u - v = p := by
  push_cast at heq
  have h3 : (m + r + p + 1) % 3 = 0 := by
    have : 3 * (m * m + r * r + p * p) + (m + r + p) = 6 * (d : ℤ) + 2 := by linarith
    omega
  let k := (m + r + p + 1) / 3
  have hk_eq : 3 * k = m + r + p + 1 := by omega
  let u := m - k
  let v := r - k
  have hp_eq : p = k - 1 - u - v := by omega
  have hquad : 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ) := by
    have h1 : m = k + u := by omega
    have h2 : r = k + v := by omega
    rw [h1, h2, hp_eq] at heq; linarith
  have huv_nn := c0_norm_nonneg u v
  have hk_nn := (pent_even_sub k).1
  have huv_le : u * u + u * v + v * v + u + v ≤ (d : ℤ) := by linarith
  have hk_le : k * (3 * k - 1) ≤ (2 * d : ℤ) := by linarith
  have hu_b : -((d + 1 : ℕ) : ℤ) ≤ u ∧ u ≤ ((d + 1 : ℕ) : ℤ) := by
    have h1 : (3 * u + 1) ^ 2 ≤ 12 * (d : ℤ) + 4 := by
      have : 3 * (2 * v + u + 1) ^ 2 + (3 * u + 1) ^ 2 = 12 * (u * u + u * v + v * v + u + v) + 4 := by ring
      nlinarith [sq_nonneg (2 * v + u + 1)]
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have hv_b : -((d + 1 : ℕ) : ℤ) ≤ v ∧ v ≤ ((d + 1 : ℕ) : ℤ) := by
    have h1 : (3 * v + 1) ^ 2 ≤ 12 * (d : ℤ) + 4 := by
      have : 3 * (2 * u + v + 1) ^ 2 + (3 * v + 1) ^ 2 = 12 * (u * u + u * v + v * v + u + v) + 4 := by ring
      nlinarith [sq_nonneg (2 * u + v + 1)]
    push_cast; exact ⟨by nlinarith, by nlinarith⟩
  exact ⟨u, v, k, hu_b, hv_b, pent_sub_le_bound hk_le, hquad, by omega, by omega, by omega⟩

lemma borweinC0_mul_fk1 : borweinC0 * fk 1 = 3 * fk 3 ^ 3 := by
  have hmain : borweinC0 * pentSeries = -extract3 1 (pentSeries ^ 3) := by
    ext d
    rw [map_neg, extract3_coeff, pentSeries_cube_coeff, borweinC0_mul_pentSeries_coeff]
    let B1 := (intIcc (d + 1) ×ˢ intIcc (d + 1)) ×ˢ intIcc d
    let B2 := (intIcc (3 * d + 1) ×ˢ intIcc (3 * d + 1)) ×ˢ intIcc (3 * d + 1)
    let S1 := B1.filter (fun t : (ℤ × ℤ) × ℤ =>
      2 * (t.1.1 * t.1.1 + t.1.1 * t.1.2 + t.1.2 * t.1.2 + t.1.1 + t.1.2) + t.2 * (3 * t.2 - 1) = (2 * d : ℤ))
    let S2 := B2.filter (fun t : (ℤ × ℤ) × ℤ =>
      t.1.1 * (3 * t.1.1 + 1) + t.1.2 * (3 * t.1.2 + 1) + t.2 * (3 * t.2 + 1) = (2 * ((3 * d + 1 : ℕ) : ℤ)))
    have hL : (∑ u ∈ intIcc (d + 1), ∑ v ∈ intIcc (d + 1), ∑ k ∈ intIcc d,
        if 2 * (u * u + u * v + v * v + u + v) + k * (3 * k - 1) = (2 * d : ℤ)
        then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ t ∈ S1, (-1 : ℤ) ^ t.2.natAbs := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
    have hR : -(∑ m ∈ intIcc (3 * d + 1), ∑ r ∈ intIcc (3 * d + 1), ∑ p ∈ intIcc (3 * d + 1),
        if m * (3 * m + 1) + r * (3 * r + 1) + p * (3 * p + 1) = (2 * ((3 * d + 1 : ℕ) : ℤ))
        then (-1 : ℤ) ^ (m.natAbs + r.natAbs + p.natAbs) else 0) =
        ∑ t ∈ S2, -((-1 : ℤ) ^ (t.1.1.natAbs + t.1.2.natAbs + t.2.natAbs)) := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_neg_distrib]
    rw [hL, hR]
    refine Finset.sum_bij (fun t _ => ((t.2 + t.1.1, t.2 + t.1.2), t.2 - 1 - t.1.1 - t.1.2)) ?_ ?_ ?_ ?_
    · intro ⟨⟨u, v⟩, k⟩ ht
      simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at ht ⊢
      obtain ⟨hu, hv, hw, hquad⟩ := borweinC0_fwd_helper ht.2
      exact ⟨⟨⟨hu, hv⟩, hw⟩, hquad⟩
    · intro ⟨⟨u1, v1⟩, k1⟩ _ ⟨⟨u2, v2⟩, k2⟩ _ heq
      have h1 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.1.1) heq
      have h2 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.1.2) heq
      have h3 := congr_arg (fun t : (ℤ × ℤ) × ℤ => t.2) heq
      dsimp at h1 h2 h3
      ext <;> dsimp <;> omega
    · intro ⟨⟨m, r⟩, p⟩ ht
      simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at ht ⊢
      obtain ⟨u, v, k, hu_b, hv_b, hk_b, hquad, hm, hr, hp⟩ := borweinC0_surj_helper ht.2
      exact ⟨((u, v), k), ⟨⟨⟨hu_b, hv_b⟩, hk_b⟩, hquad⟩, by ext <;> dsimp <;> omega⟩
    · intro ⟨⟨u, v⟩, k⟩ _
      dsimp
      rw [pow_add, pow_add, neg_one_pow_natAbs_add, neg_one_pow_natAbs_add,
        show (k + u) + (k + v) + (k - 1 - u - v) = 3 * k - 1 by ring,
        neg_one_pow_natAbs_eq_ite k, neg_one_pow_natAbs_eq_ite (3 * k - 1)]
      rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
      · have h3k : (3 * k - 1) % 2 = 1 := by omega
        simp [hk0, h3k]
      · have h3k : (3 * k - 1) % 2 = 0 := by omega
        simp [hk1, h3k]
  rw [fk1_eq_pentSeries, hmain, ← fk1_eq_pentSeries, extract3_1_fk1_cube]; ring

noncomputable def c0div3 : PowerSeries ℤ :=
  PowerSeries.mk fun d => borweinC0.coeff d / 3

lemma three_dvd_borweinC0_coeff (d : ℕ) : (3 : ℤ) ∣ borweinC0.coeff d := by
  have hmod : psMod 3 (borweinC0 * fk 1) 0 := by
    rw [borweinC0_mul_fk1]
    intro n
    rw [map_zero, sub_zero, show (3 : PowerSeries ℤ) * fk 3 ^ 3 = PowerSeries.C 3 * fk 3 ^ 3 by simp,
      PowerSeries.coeff_C_mul]
    exact dvd_mul_right 3 _
  have h0 : psMod 3 borweinC0 0 := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1) (fk_coeff_zero 1)
    rw [zero_mul]; exact hmod
  have hd := h0 d; rw [map_zero, sub_zero] at hd; exact hd

lemma three_mul_c0div3 : 3 * c0div3 = borweinC0 := by
  ext d
  rw [show (3 : PowerSeries ℤ) * c0div3 = PowerSeries.C 3 * c0div3 by simp,
    PowerSeries.coeff_C_mul]
  unfold c0div3; rw [PowerSeries.coeff_mk]
  obtain ⟨q, hq⟩ := three_dvd_borweinC0_coeff d
  omega

lemma c0div3_mul_fk1 : c0div3 * fk 1 = fk 3 ^ 3 := by
  have h := borweinC0_mul_fk1
  rw [← three_mul_c0div3, mul_assoc] at h
  ext d
  have hd := congr_arg (PowerSeries.coeff d) h
  rw [show (3 : PowerSeries ℤ) * (c0div3 * fk 1) = PowerSeries.C 3 * (c0div3 * fk 1) by simp,
    show (3 : PowerSeries ℤ) * fk 3 ^ 3 = PowerSeries.C 3 * fk 3 ^ 3 by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

/-! 2-dissections of `borweinA`, `borweinS`, and `c0div3` -/

private lemma eisen_mod2_eq_zero {m n : ℤ} (h : (m * m + m * n + n * n) % 2 = 0) :
    m % 2 = 0 ∧ n % 2 = 0 := by
  have hre : (m * m + m * n + n * n) % 2 =
      ((m % 2) * (m % 2) + (m % 2) * (n % 2) + (n % 2) * (n % 2)) % 2 := by
    simp [Int.add_emod, Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
  rcases Int.emod_two_eq_zero_or_one n with hn | hn
  · exact ⟨hm, hn⟩
  · rw [hm, hn] at hre; norm_num at hre; omega
  · rw [hm, hn] at hre; norm_num at hre; omega
  · rw [hm, hn] at hre; norm_num at hre; omega

private lemma eisen_mod2_ne_zero_zero {m n : ℤ} (h : (m * m + m * n + n * n) % 2 = 1) :
    ¬ (m % 2 = 0 ∧ n % 2 = 0) := by
  rintro ⟨hm, hn⟩
  have hre : (m * m + m * n + n * n) % 2 =
      ((m % 2) * (m % 2) + (m % 2) * (n % 2) + (n % 2) * (n % 2)) % 2 := by
    simp [Int.add_emod, Int.mul_emod]
  rw [hm, hn] at hre; norm_num at hre; omega

private lemma c0_mod2_ne_one_one {u v : ℤ} (h : (u * u + u * v + v * v + u + v) % 2 = 0) :
    ¬ (u % 2 = 1 ∧ v % 2 = 1) := by
  rintro ⟨hu, hv⟩
  have hre : (u * u + u * v + v * v + u + v) % 2 =
      ((u % 2) * (u % 2) + (u % 2) * (v % 2) + (v % 2) * (v % 2) + (u % 2) + (v % 2)) % 2 := by
    simp [Int.add_emod, Int.mul_emod]
  rw [hu, hv] at hre; norm_num at hre; omega

lemma extract2_0_borweinA : extract2 0 borweinA = substPow 2 borweinA := by
  ext d
  rw [extract2_coeff, add_zero, substPow_coeff]
  unfold borweinA
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : 2 ∣ (k + k) := ⟨k, by omega⟩
    have hdiv : (k + k) / 2 = k := by omega
    rw [ite_eq_left h2k, hdiv, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    let B1 := intIcc (2 * (k + k)) ×ˢ intIcc (2 * (k + k))
    let B2 := intIcc k ×ˢ intIcc k
    let S1 := B1.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * (k + k) : ℕ) : ℤ))
    let S2 := B2.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = (k : ℤ))
    have hL : (∑ m ∈ intIcc (2 * (k + k)), ∑ n ∈ intIcc (2 * (k + k)),
        if m * m + m * n + n * n = ((2 * (k + k) : ℕ) : ℤ) then (1 : ℤ) else 0) =
        ∑ _p ∈ S1, (1 : ℤ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
    have hR : (∑ m ∈ intIcc k, ∑ n ∈ intIcc k,
        if m * m + m * n + n * n = (k : ℤ) then (1 : ℤ) else 0) =
        ∑ _p ∈ S2, (1 : ℤ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ => (p.1 / 2, p.2 / 2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨m, n⟩ hp
      simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq⟩ := hp
      have hm2 : 2 ∣ m ∧ 2 ∣ n := by
        have ⟨hm0, hn0⟩ := eisen_mod2_eq_zero (by omega : (m * m + m * n + n * n) % 2 = 0)
        exact ⟨Int.dvd_of_emod_eq_zero hm0, Int.dvd_of_emod_eq_zero hn0⟩
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hm2
      have hdiv1 : 2 * a / 2 = a := by omega
      have hdiv2 : 2 * b / 2 = b := by omega
      rw [hdiv1, hdiv2]
      have hq : a * a + a * b + b * b = (k : ℤ) := by push_cast at heq; linarith
      have hb := eisen_norm_bound hq
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hq⟩
    · intro ⟨m1, n1⟩ hp1 ⟨m2, n2⟩ hp2 heq
      simp only [S1, Finset.mem_filter] at hp1 hp2
      have h1 := eisen_mod2_eq_zero (by have := hp1.2; omega : (m1 * m1 + m1 * n1 + n1 * n1) % 2 = 0)
      have h2 := eisen_mod2_eq_zero (by have := hp2.2; omega : (m2 * m2 + m2 * n2 + n2 * n2) % 2 = 0)
      have ha := congr_arg Prod.fst heq; have hb := congr_arg Prod.snd heq; dsimp at ha hb
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [S1, S2, B1, B2, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩ := hp
      refine ⟨(2 * a, 2 * b), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, ?_⟩
      · push_cast; linarith
      · ext <;> dsimp <;> omega
  · have hnd : ¬ 2 ∣ (2 * k + 1) := by omega
    rw [ite_eq_right hnd, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
    rw [ite_eq_right]; intro heq
    have ⟨hm0, hn0⟩ := eisen_mod2_eq_zero (by omega : (m * m + m * n + n * n) % 2 = 0)
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hm0
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero hn0
    have : 4 * (a * a + a * b + b * b) = ((2 * (2 * k + 1) : ℕ) : ℤ) := by linarith
    omega

lemma extract2_0_borweinS : extract2 0 borweinS = substPow 2 borweinS := by
  have h1 := congr_arg (extract2 0) borweinA_eq_one_add_six_S
  rw [extract2_0_borweinA, borweinA_eq_one_add_six_S, substPow_add, substPow_one (by omega),
    show (6 : PowerSeries ℤ) * borweinS = PowerSeries.C 6 * borweinS by simp,
    substPow_mul (by omega), substPow_C (by omega), extract2_add, extract2_C_mul] at h1
  have h01 : extract2 0 (1 : PowerSeries ℤ) = 1 := by
    ext d; rw [extract2_coeff, add_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hd : d = 0 <;> simp [hd]
  rw [h01] at h1
  ext d
  have hd := congr_arg (PowerSeries.coeff d) h1
  simp only [map_add, PowerSeries.coeff_C_mul] at hd
  omega

private lemma psi_mul_psi3_coeff (d : ℕ) :
    (psi * substPow 3 psi).coeff d =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        if k * (k + 1) / 2 + 3 * (r * (r + 1) / 2) = d then (1 : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hstep : ∀ a b : ℕ, a + b = d →
      psi.coeff a * (substPow 3 psi).coeff b =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        if k * (k + 1) / 2 = a ∧ 3 * (r * (r + 1) / 2) = b then (1 : ℤ) else 0 := by
    intro a b hab
    have had : a ≤ d := by omega
    have hbd : b ≤ d := by omega
    have ha : psi.coeff a = ∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = a then (1 : ℤ) else 0 := by
      unfold psi; rw [PowerSeries.coeff_mk]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right]; intro h
      have h1 : 2 * a = k * (k + 1) := by
        have := Nat.even_mul_succ_self k
        obtain ⟨t, ht⟩ := this
        omega
      have : k ≤ a := by nlinarith
      omega
    have hb : (substPow 3 psi).coeff b =
        ∑ r ∈ Finset.range (d + 1), if 3 * (r * (r + 1) / 2) = b then (1 : ℤ) else 0 := by
      rw [substPow_coeff]
      by_cases h3 : 3 ∣ b
      · rw [ite_eq_left h3]; unfold psi; rw [PowerSeries.coeff_mk]
        obtain ⟨q, rfl⟩ := h3
        have hq : 3 * q / 3 = q := by omega
        rw [hq]
        trans (∑ r ∈ Finset.range (d + 1), if r * (r + 1) / 2 = q then (1 : ℤ) else 0)
        · refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
          rw [Finset.mem_range] at hr
          rw [ite_eq_right]; intro h
          have h1 : 2 * q = r * (r + 1) := by
            obtain ⟨t, ht⟩ := Nat.even_mul_succ_self r; omega
          have : r ≤ q := by nlinarith
          omega
        · refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h : r * (r + 1) / 2 = q <;> simp [h] <;> omega
      · rw [ite_eq_right h3]; symm
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]; intro h; apply h3; exact ⟨r * (r + 1) / 2, by omega⟩
    rw [ha, hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : k * (k + 1) / 2 = a <;> by_cases h2 : 3 * (r * (r + 1) / 2) = b <;> simp [h1, h2]
  calc ∑ x ∈ Finset.antidiagonal d, psi.coeff x.1 * (substPow 3 psi).coeff x.2
      = ∑ x ∈ Finset.antidiagonal d, ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
          if k * (k + 1) / 2 = x.1 ∧ 3 * (r * (r + 1) / 2) = x.2 then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun x hx => hstep x.1 x.2 (Finset.mem_antidiagonal.mp hx)
    _ = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1), ∑ x ∈ Finset.antidiagonal d,
          if k * (k + 1) / 2 = x.1 ∧ 3 * (r * (r + 1) / 2) = x.2 then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
        by_cases hsum : k * (k + 1) / 2 + 3 * (r * (r + 1) / 2) = d
        · rw [ite_eq_left hsum]
          rw [Finset.sum_eq_single (k * (k + 1) / 2, 3 * (r * (r + 1) / 2))]
          · simp
          · intro x hx hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne; ext <;> dsimp <;> omega
          · intro h; exfalso; apply h; exact Finset.mem_antidiagonal.mpr hsum
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega

private lemma borweinA_odd_eq_three_oddodd (d : ℕ) :
    borweinA.coeff (2 * d + 1) =
      3 * (∑ p ∈ (intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)).filter
        (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧
          p.1 % 2 = 1 ∧ p.2 % 2 = 1), (1 : ℤ)) := by
  unfold borweinA; rw [PowerSeries.coeff_mk]
  let B := intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)
  let S := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ))
  let S11 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1)
  let S10 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)
  let S01 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 1)
  have hS : (∑ m ∈ intIcc (2 * d + 1), ∑ n ∈ intIcc (2 * d + 1),
      if m * m + m * n + n * n = ((2 * d + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) = ∑ _p ∈ S, (1 : ℤ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hS]
  have hunion : S = S11 ∪ (S10 ∪ S01) := by
    ext ⟨m, n⟩
    simp only [S, S11, S10, S01, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hb, heq⟩
      have hne := eisen_mod2_ne_zero_zero (by omega : (m * m + m * n + n * n) % 2 = 1)
      rcases Int.emod_two_eq_zero_or_one m with hm | hm <;>
      rcases Int.emod_two_eq_zero_or_one n with hn | hn
      · exact absurd ⟨hm, hn⟩ hne
      · right; right; exact ⟨hb, heq, hm, hn⟩
      · right; left; exact ⟨hb, heq, hm, hn⟩
      · left; exact ⟨hb, heq, hm, hn⟩
    · rintro (⟨hb, heq, _, _⟩ | ⟨hb, heq, _, _⟩ | ⟨hb, heq, _, _⟩) <;> exact ⟨hb, heq⟩
  have hdisj1 : Disjoint S11 (S10 ∪ S01) := by
    rw [Finset.disjoint_left]; intro ⟨m, n⟩ h1 h2
    simp only [S11, S10, S01, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint S10 S01 := by
    rw [Finset.disjoint_left]; intro ⟨m, n⟩ h1 h2
    simp only [S10, S01, Finset.mem_filter] at h1 h2; omega
  have hbij1 : ∑ _p ∈ S10, (1 : ℤ) = ∑ _p ∈ S11, (1 : ℤ) := by
    refine Finset.sum_bij (fun p _ => (-p.1 - p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨m, n⟩ hp
      simp only [S10, S11, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, hm, hn⟩ := hp
      have hq : (-m - n) * (-m - n) + (-m - n) * m + m * m = ((2 * d + 1 : ℕ) : ℤ) := by linarith
      have hb := eisen_norm_bound hq
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hq, by omega, by omega⟩
    · intro ⟨m1, n1⟩ _ ⟨m2, n2⟩ _ h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp at h1 h2
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [S10, S11, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, ha, hb⟩ := hp
      have hq : b * b + b * (-a - b) + (-a - b) * (-a - b) = ((2 * d + 1 : ℕ) : ℤ) := by linarith
      have hbd := eisen_norm_bound hq
      exact ⟨(b, -a - b), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hq, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  have hbij2 : ∑ _p ∈ S01, (1 : ℤ) = ∑ _p ∈ S11, (1 : ℤ) := by
    refine Finset.sum_bij (fun p _ => (p.2, -p.1 - p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨m, n⟩ hp
      simp only [S01, S11, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, hm, hn⟩ := hp
      have hq : n * n + n * (-m - n) + (-m - n) * (-m - n) = ((2 * d + 1 : ℕ) : ℤ) := by linarith
      have hb := eisen_norm_bound hq
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hq, by omega, by omega⟩
    · intro ⟨m1, n1⟩ _ ⟨m2, n2⟩ _ h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp at h1 h2
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [S01, S11, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, ha, hb⟩ := hp
      have hq : (-a - b) * (-a - b) + (-a - b) * a + a * a = ((2 * d + 1 : ℕ) : ℤ) := by linarith
      have hbd := eisen_norm_bound hq
      exact ⟨(-a - b, a), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hq, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hbij1, hbij2]; ring

private lemma oddodd_eq_two_psi_psi3 (d : ℕ) :
    (∑ _p ∈ (intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)).filter
      (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧
        p.1 % 2 = 1 ∧ p.2 % 2 = 1), (1 : ℤ)) =
      2 * (psi * substPow 3 psi).coeff d := by
  let B := intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)
  let S11 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1)
  let Spos := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ 0 < p.2)
  let Sneg := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = ((2 * d + 1 : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 1 ∧ ¬ (0 < p.2))
  have hunion : S11 = Spos ∪ Sneg := by
    ext ⟨m, n⟩; simp only [S11, Spos, Sneg, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro ⟨m, n⟩ h1 h2
    simp only [Spos, Sneg, Finset.mem_filter] at h1 h2; exact h2.2.2.2.2 h1.2.2.2.2
  have hneg : ∑ _p ∈ Sneg, (1 : ℤ) = ∑ _p ∈ Spos, (1 : ℤ) := by
    refine Finset.sum_bij (fun p _ => (-p.1, -p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨m, n⟩ hp
      simp only [Sneg, Spos, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩, heq, hm, hn, hnp⟩ := hp
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith, by omega, by omega, by omega⟩
    · intro ⟨m1, n1⟩ _ ⟨m2, n2⟩ _ h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp at h1 h2
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [Sneg, Spos, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq, ha, hb, hbp⟩ := hp
      exact ⟨(-a, -b), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by linarith, by omega, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  have hpos : ∑ _p ∈ Spos, (1 : ℤ) = (psi * substPow 3 psi).coeff d := by
    rw [psi_mul_psi3_coeff]
    let T := (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter
      (fun kr : ℕ × ℕ => kr.1 * (kr.1 + 1) / 2 + 3 * (kr.2 * (kr.2 + 1) / 2) = d)
    have hT : (∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (d + 1),
        if k * (k + 1) / 2 + 3 * (r * (r + 1) / 2) = d then (1 : ℤ) else 0) = ∑ _kr ∈ T, (1 : ℤ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter]
    rw [hT]
    refine Finset.sum_bij
      (fun p _ => ((if 0 < 2 * p.1 + p.2 then ((2 * p.1 + p.2 - 1) / 2).toNat
                    else ((-(2 * p.1 + p.2) - 1) / 2).toNat), ((p.2 - 1) / 2).toNat))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨m, n⟩ hp
      simp only [Spos, T, B, Finset.mem_filter, Finset.mem_product, mem_intIcc, Finset.mem_range] at hp ⊢
      obtain ⟨_, heq, hm, hn, hnp⟩ := hp
      let r : ℕ := ((n - 1) / 2).toNat
      have hr : (n : ℤ) = 2 * (r : ℤ) + 1 := by omega
      let s : ℤ := 2 * m + n
      have hs_odd : s % 2 = 1 := by omega
      have hsq : s * s + 3 * n * n = 8 * (d : ℤ) + 4 := by push_cast at heq; linarith
      let k : ℕ := if 0 < s then ((s - 1) / 2).toNat else ((-s - 1) / 2).toNat
      have hk_sq : (2 * (k : ℤ) + 1) ^ 2 = s * s := by
        by_cases hs : 0 < s
        · have hk : (k : ℤ) = (s - 1) / 2 := by simp [k, hs]; omega
          have : 2 * (k : ℤ) + 1 = s := by omega
          rw [this]; ring
        · have hk : (k : ℤ) = (-s - 1) / 2 := by simp [k, hs]; omega
          have : 2 * (k : ℤ) + 1 = -s := by omega
          rw [this]; ring
      have heq_nat : k * (k + 1) + 3 * (r * (r + 1)) = 2 * d := by
        have h1 : 4 * ((k : ℤ) * ((k : ℤ) + 1) + 3 * ((r : ℤ) * ((r : ℤ) + 1))) = 8 * (d : ℤ) := by
          have : (2 * (k : ℤ) + 1) ^ 2 + 3 * (2 * (r : ℤ) + 1) ^ 2 = 8 * (d : ℤ) + 4 := by
            rw [hk_sq, ← hr]; linarith
          linarith
        zify; linarith
      have hk2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have hr2 : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
      have hsum : k * (k + 1) / 2 + 3 * (r * (r + 1) / 2) = d := by omega
      have hkb : k < d + 1 := by
        have : k ≤ k * (k + 1) / 2 := by
          rcases k with _ | k'
          · omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        omega
      have hrb : r < d + 1 := by
        have : r ≤ r * (r + 1) / 2 := by
          rcases r with _ | r'
          · omega
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
        omega
      exact ⟨⟨hkb, hrb⟩, hsum⟩
    · intro ⟨m1, n1⟩ hp1 ⟨m2, n2⟩ hp2 heq
      simp only [Spos, Finset.mem_filter] at hp1 hp2
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq; dsimp at h1 h2
      have hn_eq : n1 = n2 := by omega
      subst hn_eq
      have hm1 := hp1.2.2.1; have hm2 := hp2.2.2.1; have hn := hp1.2.2.2.1
      have hs1_odd : (2 * m1 + n1) % 2 = 1 := by omega
      have hs2_odd : (2 * m2 + n1) % 2 = 1 := by omega
      have habs : 2 * m1 + n1 = 2 * m2 + n1 ∨ 2 * m1 + n1 = -(2 * m2 + n1) := by
        by_cases c1 : 0 < 2 * m1 + n1 <;> by_cases c2 : 0 < 2 * m2 + n1 <;> simp [c1, c2] at h1 <;> omega
      rcases habs with h | h
      · ext <;> dsimp <;> omega
      · exfalso; omega
    · intro ⟨k, r⟩ hkr
      simp only [T, Spos, B, Finset.mem_filter, Finset.mem_product, mem_intIcc, Finset.mem_range] at hkr ⊢
      obtain ⟨⟨_, _⟩, hsum⟩ := hkr
      have hk2 : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have hr2 : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
      have heq2 : k * (k + 1) + 3 * (r * (r + 1)) = 2 * d := by omega
      let n : ℤ := 2 * (r : ℤ) + 1
      let s : ℤ := if ((k : ℤ) - (r : ℤ)) % 2 = 1 then 2 * (k : ℤ) + 1 else -(2 * (k : ℤ) + 1)
      have hs_parity : (s - n) % 4 = 2 := by
        by_cases hkrp : ((k : ℤ) - (r : ℤ)) % 2 = 1
        · simp [s, n, hkrp]; omega
        · simp [s, n, hkrp]; omega
      let m : ℤ := (s - n) / 2
      have hm_eq : 2 * m + n = s := by omega
      have hm_odd : m % 2 = 1 := by omega
      have hn_odd : n % 2 = 1 := by omega
      have hn_pos : 0 < n := by omega
      have hsq : m * m + m * n + n * n = ((2 * d + 1 : ℕ) : ℤ) := by
        have hs2 : s * s = (2 * (k : ℤ) + 1) ^ 2 := by
          by_cases hkrp : ((k : ℤ) - (r : ℤ)) % 2 = 1 <;> simp [s, hkrp] <;> ring
        have h4 : 4 * (m * m + m * n + n * n) = s * s + 3 * n * n := by
          rw [← hm_eq]; ring
        have hkrz : (k : ℤ) * ((k : ℤ) + 1) + 3 * ((r : ℤ) * ((r : ℤ) + 1)) = 2 * (d : ℤ) := by
          exact_mod_cast heq2
        push_cast; nlinarith
      have hbd := eisen_norm_bound hsq
      refine ⟨(m, n), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hsq, hm_odd, hn_odd, hn_pos⟩, ?_⟩
      ext <;> dsimp
      · rw [hm_eq]
        by_cases hkrp : ((k : ℤ) - (r : ℤ)) % 2 = 1
        · simp [s, hkrp]; omega
        · simp [s, hkrp]; omega
      · simp [n]
  change ∑ _p ∈ S11, (1 : ℤ) = _
  rw [hunion, Finset.sum_union hdisj, hneg, hpos]; ring

lemma extract2_1_borweinA : extract2 1 borweinA = 6 * (psi * substPow 3 psi) := by
  ext d
  rw [extract2_coeff, show (6 : PowerSeries ℤ) * (psi * substPow 3 psi) = PowerSeries.C 6 * (psi * substPow 3 psi) by simp,
    PowerSeries.coeff_C_mul, borweinA_odd_eq_three_oddodd, oddodd_eq_two_psi_psi3]
  ring

lemma extract2_1_borweinS : extract2 1 borweinS = psi * substPow 3 psi := by
  have h1 := congr_arg (extract2 1) borweinA_eq_one_add_six_S
  rw [extract2_1_borweinA,
    show (6 : PowerSeries ℤ) * borweinS = PowerSeries.C 6 * borweinS by simp,
    extract2_add, extract2_C_mul] at h1
  have h11 : extract2 1 (1 : PowerSeries ℤ) = 0 := by
    ext d; rw [extract2_coeff, PowerSeries.coeff_one, map_zero, ite_eq_right (by omega)]
  rw [h11, zero_add] at h1
  ext d
  have hd := congr_arg (PowerSeries.coeff d) h1
  rw [show (6 : PowerSeries ℤ) * (psi * substPow 3 psi) = PowerSeries.C 6 * (psi * substPow 3 psi) by simp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hd
  omega

private lemma borweinC0_even_eq_three_eveneven (d : ℕ) :
    borweinC0.coeff (2 * d) =
      3 * (∑ p ∈ (intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)).filter
        (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ) ∧
          p.1 % 2 = 0 ∧ p.2 % 2 = 0), (1 : ℤ)) := by
  unfold borweinC0; rw [PowerSeries.coeff_mk]
  let B := intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)
  let S := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ))
  let S00 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ) ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0)
  let S01 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ) ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 1)
  let S10 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ) ∧ p.1 % 2 = 1 ∧ p.2 % 2 = 0)
  have hS : (∑ m ∈ intIcc (2 * d + 1), ∑ n ∈ intIcc (2 * d + 1),
      if m * m + m * n + n * n + m + n = ((2 * d : ℕ) : ℤ) then (1 : ℤ) else 0) = ∑ _p ∈ S, (1 : ℤ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hS]
  have hunion : S = S00 ∪ (S01 ∪ S10) := by
    ext ⟨u, v⟩
    simp only [S, S00, S01, S10, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hb, heq⟩
      have hne := c0_mod2_ne_one_one (by omega : (u * u + u * v + v * v + u + v) % 2 = 0)
      rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
      rcases Int.emod_two_eq_zero_or_one v with hv | hv
      · left; exact ⟨hb, heq, hu, hv⟩
      · right; left; exact ⟨hb, heq, hu, hv⟩
      · right; right; exact ⟨hb, heq, hu, hv⟩
      · exact absurd ⟨hu, hv⟩ hne
    · rintro (⟨hb, heq, _, _⟩ | ⟨hb, heq, _, _⟩ | ⟨hb, heq, _, _⟩) <;> exact ⟨hb, heq⟩
  have hdisj1 : Disjoint S00 (S01 ∪ S10) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint S01 S10 := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [S01, S10, Finset.mem_filter] at h1 h2; omega
  have hbij1 : ∑ _p ∈ S01, (1 : ℤ) = ∑ _p ∈ S00, (1 : ℤ) := by
    refine Finset.sum_bij (fun p _ => (-1 - p.1 - p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨u, v⟩ hp
      simp only [S01, S00, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, hu, hv⟩ := hp
      have hq : (-1 - u - v) * (-1 - u - v) + (-1 - u - v) * u + u * u + (-1 - u - v) + u = ((2 * d : ℕ) : ℤ) := by linarith
      have hb := c0_norm_bound hq
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hq, by omega, by omega⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp at h1 h2
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [S01, S00, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, ha, hb⟩ := hp
      have hq : b * b + b * (-1 - a - b) + (-1 - a - b) * (-1 - a - b) + b + (-1 - a - b) = ((2 * d : ℕ) : ℤ) := by linarith
      have hbd := c0_norm_bound hq
      exact ⟨(b, -1 - a - b), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hq, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  have hbij2 : ∑ _p ∈ S10, (1 : ℤ) = ∑ _p ∈ S00, (1 : ℤ) := by
    refine Finset.sum_bij (fun p _ => (p.2, -1 - p.1 - p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨u, v⟩ hp
      simp only [S10, S00, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, hu, hv⟩ := hp
      have hq : v * v + v * (-1 - u - v) + (-1 - u - v) * (-1 - u - v) + v + (-1 - u - v) = ((2 * d : ℕ) : ℤ) := by linarith
      have hb := c0_norm_bound hq
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hq, by omega, by omega⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      have h1 := congr_arg Prod.fst h; have h2 := congr_arg Prod.snd h; dsimp at h1 h2
      ext <;> dsimp <;> omega
    · intro ⟨a, b⟩ hp
      simp only [S10, S00, B, Finset.mem_filter, Finset.mem_product, mem_intIcc] at hp ⊢
      obtain ⟨_, heq, ha, hb⟩ := hp
      have hq : (-1 - a - b) * (-1 - a - b) + (-1 - a - b) * a + a * a + (-1 - a - b) + a = ((2 * d : ℕ) : ℤ) := by linarith
      have hbd := c0_norm_bound hq
      exact ⟨(-1 - a - b, a), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hq, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
  rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2, hbij1, hbij2]; ring

private lemma psi0_coeff_intIcc (d : ℕ) :
    psi0.coeff d = ∑ r ∈ intIcc d, if r * (3 * r + 1) = (2 * d : ℤ) then (1 : ℤ) else 0 := by
  unfold psi0; rw [PowerSeries.coeff_mk]
  have hsplit : intIcc d = {0} ∪ ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    ext x; simp only [mem_intIcc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · right; right; exact ⟨(-x).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hd1 : Disjoint ({0} : Finset ℤ) ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)) ∪
      (Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x hx h2
    simp only [Finset.mem_singleton] at hx; subst hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at h2
    rcases h2 with ⟨k, ⟨h1, _⟩, hk⟩ | ⟨k, ⟨h1, _⟩, hk⟩ <;> omega
  have hd2 : Disjoint ((Finset.Icc 1 d).image (fun k : ℕ => (k : ℤ)))
      ((Finset.Icc 1 d).image (fun k : ℕ => -(k : ℤ))) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
    obtain ⟨k1, ⟨hk1, _⟩, rfl⟩ := h1; obtain ⟨k2, ⟨hk2, _⟩, hk⟩ := h2; omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
    Finset.sum_image (fun a _ b _ h => by omega), Finset.sum_image (fun a _ b _ h => by omega)]
  have h0 : (if d = 0 then (1 : ℤ) else 0) = if (0 : ℤ) * (3 * 0 + 1) = (2 * d : ℤ) then 1 else 0 := by
    by_cases hd : d = 0 <;> simp [hd]
  have hp : (∑ k ∈ Finset.Icc 1 d, if k * (3 * k + 1) / 2 = d then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 d, if (k : ℤ) * (3 * (k : ℤ) + 1) = (2 * d : ℤ) then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : 2 ∣ k * (3 * k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (3 * (t + t) + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
    by_cases h : k * (3 * k + 1) / 2 = d
    · rw [ite_eq_left h, ite_eq_left]; exact_mod_cast (show k * (3 * k + 1) = 2 * d by omega)
    · rw [ite_eq_right h, ite_eq_right]; intro hz; apply h
      have : k * (3 * k + 1) = 2 * d := by exact_mod_cast hz
      omega
  have hn : (∑ k ∈ Finset.Icc 1 d, if k * (3 * k - 1) / 2 = d then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.Icc 1 d, if -(k : ℤ) * (3 * -(k : ℤ) + 1) = (2 * d : ℤ) then 1 else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hev : 2 ∣ k * (3 * k - 1) := two_dvd_mul_three_sub_one k hk1
    have heq_z : -(k : ℤ) * (3 * -(k : ℤ) + 1) = ((k * (3 * k - 1) : ℕ) : ℤ) := by
      have : (3 * k - 1 : ℕ) + 1 = 3 * k := by omega
      zify [show 1 ≤ 3 * k by omega]; ring
    rw [heq_z]
    by_cases h : k * (3 * k - 1) / 2 = d
    · rw [ite_eq_left h, ite_eq_left]; exact_mod_cast (show k * (3 * k - 1) = 2 * d by omega)
    · rw [ite_eq_right h, ite_eq_right]; intro hz; apply h
      have : k * (3 * k - 1) = 2 * d := by exact_mod_cast hz
      omega
  rw [h0, hp, hn, add_assoc]

private lemma psi_mul_psi0_coeff (d : ℕ) :
    (psi * psi0).coeff d =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ intIcc d,
        if (k : ℤ) * ((k : ℤ) + 1) + r * (3 * r + 1) = (2 * d : ℤ) then (1 : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hstep : ∀ a b : ℕ, a + b = d →
      psi.coeff a * psi0.coeff b =
      ∑ k ∈ Finset.range (d + 1), ∑ r ∈ intIcc d,
        if (k : ℤ) * ((k : ℤ) + 1) = (2 * a : ℤ) ∧ r * (3 * r + 1) = (2 * b : ℤ) then (1 : ℤ) else 0 := by
    intro a b hab
    have ha : psi.coeff a = ∑ k ∈ Finset.range (d + 1), if (k : ℤ) * ((k : ℤ) + 1) = (2 * a : ℤ) then (1 : ℤ) else 0 := by
      unfold psi; rw [PowerSeries.coeff_mk]
      trans (∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = a then (1 : ℤ) else 0)
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        rw [Finset.mem_range] at hk; rw [ite_eq_right]; intro h
        have h1 : 2 * a = k * (k + 1) := by obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k; omega
        have : k ≤ a := by nlinarith
        omega
      · refine Finset.sum_congr rfl fun k _ => ?_
        have h2 := Nat.even_mul_succ_self k |>.two_dvd
        by_cases h : k * (k + 1) / 2 = a
        · rw [ite_eq_left h, ite_eq_left]; exact_mod_cast (show k * (k + 1) = 2 * a by omega)
        · rw [ite_eq_right h, ite_eq_right]; intro hz; apply h
          have : k * (k + 1) = 2 * a := by exact_mod_cast hz
          omega
    have hb : psi0.coeff b = ∑ r ∈ intIcc d, if r * (3 * r + 1) = (2 * b : ℤ) then (1 : ℤ) else 0 := by
      rw [psi0_coeff_intIcc]
      refine Finset.sum_subset (fun x hx => by simp only [mem_intIcc] at hx ⊢; omega) fun r _ hr => ?_
      rw [ite_eq_right]; intro h; apply hr; rw [mem_intIcc]; exact pent_bound h
    rw [ha, hb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : (k : ℤ) * ((k : ℤ) + 1) = (2 * a : ℤ) <;>
    by_cases h2 : r * (3 * r + 1) = (2 * b : ℤ) <;> simp [h1, h2]
  calc ∑ x ∈ Finset.antidiagonal d, psi.coeff x.1 * psi0.coeff x.2
      = ∑ x ∈ Finset.antidiagonal d, ∑ k ∈ Finset.range (d + 1), ∑ r ∈ intIcc d,
          if (k : ℤ) * ((k : ℤ) + 1) = (2 * x.1 : ℤ) ∧ r * (3 * r + 1) = (2 * x.2 : ℤ) then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun x hx => hstep x.1 x.2 (Finset.mem_antidiagonal.mp hx)
    _ = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ intIcc d, ∑ x ∈ Finset.antidiagonal d,
          if (k : ℤ) * ((k : ℤ) + 1) = (2 * x.1 : ℤ) ∧ r * (3 * r + 1) = (2 * x.2 : ℤ) then (1 : ℤ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
        by_cases hsum : (k : ℤ) * ((k : ℤ) + 1) + r * (3 * r + 1) = (2 * d : ℤ)
        · rw [ite_eq_left hsum]
          have hr_ev := pent_even_pos r
          have hk_ev : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
          let a : ℕ := k * (k + 1) / 2
          let b : ℕ := (r * (3 * r + 1) / 2).toNat
          have ha_eq : (k : ℤ) * ((k : ℤ) + 1) = (2 * a : ℤ) := by
            have : k * (k + 1) = 2 * a := by omega
            exact_mod_cast this
          have hb_eq : r * (3 * r + 1) = (2 * b : ℤ) := by omega
          have hab : a + b = d := by omega
          rw [Finset.sum_eq_single (a, b)]
          · simp [ha_eq, hb_eq]
          · intro x hx hne; rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hne; ext <;> dsimp <;> omega
          · intro h; exfalso; apply h; exact Finset.mem_antidiagonal.mpr hab
        · rw [ite_eq_right hsum]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hxd := Finset.mem_antidiagonal.mp hx
          rw [ite_eq_right]; rintro ⟨h1, h2⟩; apply hsum; omega

lemma extract2_0_c0div3 : extract2 0 c0div3 = psi * psi0 := by
  ext d
  rw [extract2_coeff, add_zero]
  unfold c0div3; rw [PowerSeries.coeff_mk, borweinC0_even_eq_three_eveneven]
  rw [Int.mul_ediv_cancel_left _ (by norm_num : (3 : ℤ) ≠ 0), psi_mul_psi0_coeff]
  let B := intIcc (2 * d + 1) ×ˢ intIcc (2 * d + 1)
  let S00 := B.filter (fun p : ℤ × ℤ => p.1 * p.1 + p.1 * p.2 + p.2 * p.2 + p.1 + p.2 = ((2 * d : ℕ) : ℤ) ∧ p.1 % 2 = 0 ∧ p.2 % 2 = 0)
  let T := (Finset.range (d + 1) ×ˢ intIcc d).filter
    (fun kr : ℕ × ℤ => (kr.1 : ℤ) * ((kr.1 : ℤ) + 1) + kr.2 * (3 * kr.2 + 1) = (2 * d : ℤ))
  have hT : (∑ k ∈ Finset.range (d + 1), ∑ r ∈ intIcc d,
      if (k : ℤ) * ((k : ℤ) + 1) + r * (3 * r + 1) = (2 * d : ℤ) then (1 : ℤ) else 0) = ∑ _kr ∈ T, (1 : ℤ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
  rw [hT]
  refine Finset.sum_bij
    (fun p _ => ((if 0 ≤ p.1 + p.2 / 2 then (p.1 + p.2 / 2).toNat else (-1 - (p.1 + p.2 / 2)).toNat), p.2 / 2))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨u, v⟩ hp
    simp only [S00, T, B, Finset.mem_filter, Finset.mem_product, mem_intIcc, Finset.mem_range] at hp ⊢
    obtain ⟨_, heq, hu, hv⟩ := hp
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero hu
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero hv
    have hb2 : 2 * b / 2 = b := by omega
    rw [hb2]
    let s : ℤ := 2 * a + b
    let k : ℕ := if 0 ≤ s then s.toNat else (-1 - s).toNat
    have hk_eq : (k : ℤ) * ((k : ℤ) + 1) = s * (s + 1) := by
      by_cases hs : 0 ≤ s
      · have : (k : ℤ) = s := by simp [k, hs]
        rw [this]
      · have : (k : ℤ) = -1 - s := by simp [k, hs]; omega
        rw [this]; ring
    have hsum : (k : ℤ) * ((k : ℤ) + 1) + b * (3 * b + 1) = (2 * d : ℤ) := by
      rw [hk_eq]; simp only [s]; push_cast at heq; linarith
    have hb_nn := (pent_even_pos b).1
    have hk_le : (k : ℤ) * ((k : ℤ) + 1) ≤ (2 * d : ℤ) := by linarith
    have hb_le : b * (3 * b + 1) ≤ (2 * d : ℤ) := by nlinarith
    have hkb : k < d + 1 := by
      rcases k with _ | k'
      · omega
      · have h1 : (k' + 1 : ℤ) ≤ (d : ℤ) := by push_cast at hk_le; nlinarith
        omega
    exact ⟨⟨hkb, pent_le_bound hb_le⟩, hsum⟩
  · intro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
    simp only [S00, Finset.mem_filter] at hp1 hp2
    have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq; dsimp at h1 h2
    have hv_eq : v1 = v2 := by omega
    subst hv_eq
    have hu1 := hp1.2.2.1; have hu2 := hp2.2.2.1; have hv := hp1.2.2.2
    have hs : u1 + v1 / 2 = u2 + v1 / 2 ∨ u1 + v1 / 2 = -1 - (u2 + v1 / 2) := by
      by_cases c1 : 0 ≤ u1 + v1 / 2 <;> by_cases c2 : 0 ≤ u2 + v1 / 2 <;> simp [c1, c2] at h1 <;> omega
    rcases hs with h | h
    · ext <;> dsimp <;> omega
    · exfalso; omega
  · intro ⟨k, r⟩ hkr
    simp only [T, S00, B, Finset.mem_filter, Finset.mem_product, mem_intIcc, Finset.mem_range] at hkr ⊢
    obtain ⟨⟨_, _⟩, hsum⟩ := hkr
    let s : ℤ := if ((k : ℤ) - r) % 2 = 0 then (k : ℤ) else -1 - (k : ℤ)
    have hsr : (s - r) % 2 = 0 := by
      by_cases h : ((k : ℤ) - r) % 2 = 0 <;> simp [s, h] <;> omega
    let a : ℤ := (s - r) / 2
    have ha_eq : 2 * a + r = s := by omega
    have hs_eq : s * (s + 1) = (k : ℤ) * ((k : ℤ) + 1) := by
      by_cases h : ((k : ℤ) - r) % 2 = 0 <;> simp [s, h] <;> ring
    have hq : (2 * a) * (2 * a) + (2 * a) * (2 * r) + (2 * r) * (2 * r) + (2 * a) + (2 * r) = ((2 * d : ℕ) : ℤ) := by
      have : s * (s + 1) + r * (3 * r + 1) = (2 * d : ℤ) := by rw [hs_eq]; exact hsum
      rw [← ha_eq] at this; push_cast; linarith
    have hbd := c0_norm_bound hq
    refine ⟨(2 * a, 2 * r), ⟨⟨⟨hbd.1, hbd.2.1⟩, ⟨hbd.2.2.1, hbd.2.2.2⟩⟩, hq, by omega, by omega⟩, ?_⟩
    have hr2 : 2 * r / 2 = r := by omega
    ext <;> dsimp
    · rw [hr2, ha_eq]
      by_cases h : ((k : ℤ) - r) % 2 = 0 <;> simp [s, h] <;> omega
    · exact hr2



/-! Multiplicative inverses of power series with unit leading term -/

noncomputable def psInvAux (u : PowerSeries ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    -(∑ i ∈ (Finset.Icc 1 (n + 1)).attach,
        have : n + 1 - i.1 < n + 1 := by have := (Finset.mem_Icc.mp i.2).1; omega
        u.coeff i.1 * psInvAux u (n + 1 - i.1))

lemma psInvAux_zero (u : PowerSeries ℤ) : psInvAux u 0 = 1 := by
  rw [psInvAux]

lemma psInvAux_succ (u : PowerSeries ℤ) (n : ℕ) :
    psInvAux u (n + 1) = -(∑ i ∈ Finset.Icc 1 (n + 1), u.coeff i * psInvAux u (n + 1 - i)) := by
  rw [psInvAux]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) (fun i => u.coeff i * psInvAux u (n + 1 - i))

noncomputable def psInv (u : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk (psInvAux u)

lemma mul_psInv {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) : u * psInv u = 1 := by
  ext d
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases d with
  | zero =>
    rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ite_eq_left rfl, hu, one_mul]
    unfold psInv; rw [PowerSeries.coeff_mk, psInvAux_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    have hsplit : Finset.antidiagonal (n + 1) =
        insert (0, n + 1) ((Finset.Icc 1 (n + 1)).image (fun i => (i, n + 1 - i))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · intro hab
        rcases Nat.eq_zero_or_pos a with rfl | ha
        · left; exact ⟨rfl, by omega⟩
        · right; exact ⟨a, ⟨ha, by omega⟩, rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨i, ⟨hi1, hi2⟩, rfl, rfl⟩) <;> omega
    have hnotmem : (0, n + 1) ∉ (Finset.Icc 1 (n + 1)).image (fun i => (i, n + 1 - i)) := by
      simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, not_exists, not_and]
      intro i hi h0 _; omega
    rw [hsplit, Finset.sum_insert hnotmem,
      Finset.sum_image (fun a _ b _ h => congr_arg Prod.fst h)]
    have hc : ∀ k, (psInv u).coeff k = psInvAux u k := fun k => by unfold psInv; rw [PowerSeries.coeff_mk]
    simp only [hc, hu, one_mul, psInvAux_succ]
    ring

lemma psInv_mul {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) : psInv u * u = 1 := by
  rw [mul_comm, mul_psInv hu]

lemma psInv_coeff_zero {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) : (psInv u).coeff 0 = 1 := by
  have h := congr_arg (PowerSeries.coeff 0) (mul_psInv hu)
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hu, one_mul,
    PowerSeries.coeff_one, ite_eq_left rfl] at h
  exact h

lemma fk_mul_inv (k : ℕ) : fk k * psInv (fk k) = 1 := mul_psInv (fk_coeff_zero k)

lemma psInv_fk_mul (k : ℕ) : psInv (fk k) * fk k = 1 := psInv_mul (fk_coeff_zero k)

lemma substPow_psInv_fk {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    substPow m (psInv (fk k)) = psInv (fk (m * k)) := by
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk (m * k)) (fk_coeff_zero _)
  rw [fk_mul_inv, ← substPow_fk hm hk, ← substPow_mul hm, fk_mul_inv, substPow_one hm]

lemma substNeg_psInv {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) :
    substNeg (psInv u) = psInv (substNeg u) := by
  have h0 : (substNeg u).coeff 0 = 1 := by rw [substNeg_coeff]; simp [hu]
  apply mul_left_cancel_of_coeff_zero_eq_one (u := substNeg u) h0
  rw [mul_psInv h0, ← substNeg_mul, mul_psInv hu, substNeg_one]

lemma psMod_C_mul_left {m : ℤ} (c : ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod (c * m) (PowerSeries.C c * p) (PowerSeries.C c * q) := by
  intro d
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← mul_sub]
  exact mul_dvd_mul_left c (h d)

lemma psMod_int_mul_left {m : ℤ} (c : ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod (c * m) ((c : PowerSeries ℤ) * p) ((c : PowerSeries ℤ) * q) := by
  simpa using psMod_C_mul_left c h

lemma C_three_mul (p : PowerSeries ℤ) : (3 : PowerSeries ℤ) * p = PowerSeries.C 3 * p := by simp

lemma substPow_X {k : ℕ} (hk : 0 < k) : substPow k (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ k := by
  simpa using substPow_X_pow hk 1

lemma coeff_zero_mul_eq_one {u v : PowerSeries ℤ} (hu : u.coeff 0 = 1) (hv : v.coeff 0 = 1) :
    (u * v).coeff 0 = 1 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hu, hv, mul_one]

lemma coeff_zero_pow_eq_one {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) (n : ℕ) :
    (u ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact coeff_zero_mul_eq_one ih hu

lemma psMod_substPow_inj {m : ℤ} {k : ℕ} (hk : 0 < k) {p q : PowerSeries ℤ}
    (h : psMod m (substPow k p) (substPow k q)) : psMod m p q := by
  intro d
  have hd := h (k * d)
  rw [substPow_coeff_mul hk, substPow_coeff_mul hk] at hd
  exact hd


lemma extract3_C_mul (r : ℕ) (c : ℤ) (p : PowerSeries ℤ) :
    extract3 r (PowerSeries.C c * p) = PowerSeries.C c * extract3 r p := by
  ext d; rw [extract3_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, extract3_coeff]

lemma extract3_substPow3_mul {r : ℕ} (hr : r < 3) (p q : PowerSeries ℤ) :
    extract3 r (substPow 3 p * q) = p * extract3 r q := by
  rw [mul_comm, extract3_mul_substPow3 hr, mul_comm]

/-! Step 1: Exact 3-dissection of `Akps 3` -/

lemma fk1_cube_dissect :
    fk 1 ^ 3 = substPow 3 (extract3 0 jacobiCube) - 3 * PowerSeries.X * fk 9 ^ 3 := by
  have h9 : substPow 9 jacobiCube = fk 9 ^ 3 := by
    rw [← fk1_cube_eq_jacobiCube, substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  calc fk 1 ^ 3 = jacobiCube := fk1_cube_eq_jacobiCube
    _ = substPow 3 (extract3 0 jacobiCube) - 3 * PowerSeries.X * substPow 9 jacobiCube := jacobiCube_dissect
    _ = substPow 3 (extract3 0 jacobiCube) - 3 * PowerSeries.X * fk 9 ^ 3 := by rw [h9]

lemma Akps3_mul_substPow3_decomp :
    let J0 := extract3 0 jacobiCube
    let J02 := substPow 2 J0
    let A := substPow 3 J0
    let B := 3 * PowerSeries.X * fk 9 ^ 3
    let A2 := substPow 3 J02
    let B2 := 3 * PowerSeries.X ^ 2 * fk 18 ^ 3
    Akps 3 * substPow 3 (fk 1 ^ 15 * fk 2 ^ 9) =
      substPow 3 (fk 3 ^ 3 * fk 6 ^ 3) * (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) := by
  intro J0 J02 A B A2 B2
  have h1 : fk 1 ^ 3 * (A ^ 2 + A * B + B ^ 2) * fk 9 ^ 3 = fk 3 ^ 12 := by
    have hsub := congr_arg (substPow 3) fk3_cube_mul_J0_cube_sub
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_sub, substPow_pow (by omega),
      show (27 : PowerSeries ℤ) * PowerSeries.X * fk 3 ^ 9 =
        PowerSeries.C 27 * PowerSeries.X ^ 1 * fk 3 ^ 9 by simp,
      substPow_mul (by omega), substPow_mul (by omega), substPow_C (by omega),
      substPow_X_pow (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega)] at hsub
    have hab : fk 1 ^ 3 = A - B := fk1_cube_dissect
    rw [hab]
    calc (A - B) * (A ^ 2 + A * B + B ^ 2) * fk 9 ^ 3
        = fk 9 ^ 3 * (A ^ 3 - B ^ 3) := by ring
      _ = fk 9 ^ 3 * (substPow 3 J0 ^ 3 - 27 * PowerSeries.X ^ 3 * fk 9 ^ 9) := by
          dsimp only [A, B]; ring
      _ = fk 3 ^ 12 := by simpa [mul_assoc] using hsub
  have h2 : fk 2 ^ 3 * (A2 ^ 2 + A2 * B2 + B2 ^ 2) * fk 18 ^ 3 = fk 6 ^ 12 := by
    have h := congr_arg (substPow 2) h1
    rw [substPow_mul (by omega), substPow_mul (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_add, substPow_add, substPow_pow (by omega), substPow_mul (by omega),
      substPow_pow (by omega)] at h
    have hA : substPow 2 A = A2 := by
      dsimp only [A, A2, J02]; rw [substPow_substPow (by omega) (by omega),
        substPow_substPow (by omega) (by omega)]
    have hB : substPow 2 B = B2 := by
      dsimp only [B, B2]
      rw [show (3 : PowerSeries ℤ) * PowerSeries.X * fk 9 ^ 3 =
        PowerSeries.C 3 * PowerSeries.X ^ 1 * fk 9 ^ 3 by simp,
        substPow_mul (by omega), substPow_mul (by omega), substPow_C (by omega),
        substPow_X_pow (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
      simp
    rw [hA, hB] at h; exact h
  have hG : Akps 3 * (fk 1 ^ 3 * fk 2 ^ 3 * fk 3 ^ 3) = fk 6 ^ 3 := by
    have h := Akps3_mul_fk; rw [mul_pow, mul_pow] at h; exact h
  have hfull : Akps 3 * (fk 3 ^ 15 * fk 6 ^ 12) =
      fk 6 ^ 3 * (fk 9 ^ 3 * fk 18 ^ 3) * (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) := by
    calc Akps 3 * (fk 3 ^ 15 * fk 6 ^ 12)
        = Akps 3 * fk 3 ^ 3 * (fk 3 ^ 12 * fk 6 ^ 12) := by ring
      _ = Akps 3 * fk 3 ^ 3 *
            ((fk 1 ^ 3 * (A ^ 2 + A * B + B ^ 2) * fk 9 ^ 3) *
             (fk 2 ^ 3 * (A2 ^ 2 + A2 * B2 + B2 ^ 2) * fk 18 ^ 3)) := by rw [← h1, ← h2]
      _ = (Akps 3 * (fk 1 ^ 3 * fk 2 ^ 3 * fk 3 ^ 3)) * (fk 9 ^ 3 * fk 18 ^ 3) *
            (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) := by ring
      _ = fk 6 ^ 3 * (fk 9 ^ 3 * fk 18 ^ 3) * (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) := by
          rw [hG]
  have hcancel : Akps 3 * (fk 3 ^ 15 * fk 6 ^ 9) =
      (fk 9 ^ 3 * fk 18 ^ 3) * (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) := by
    apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 6 ^ 3) (coeff_zero_pow_eq_one (fk_coeff_zero 6) 3)
    calc fk 6 ^ 3 * (Akps 3 * (fk 3 ^ 15 * fk 6 ^ 9))
        = Akps 3 * (fk 3 ^ 15 * fk 6 ^ 12) := by ring
      _ = fk 6 ^ 3 * ((fk 9 ^ 3 * fk 18 ^ 3) * (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2)) := by
          rw [hfull]; ring
  have hs1 : substPow 3 (fk 1 ^ 15 * fk 2 ^ 9) = fk 3 ^ 15 * fk 6 ^ 9 := by
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  have hs2 : substPow 3 (fk 3 ^ 3 * fk 6 ^ 3) = fk 9 ^ 3 * fk 18 ^ 3 := by
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  rw [hs1, hs2]; exact hcancel


lemma borweinA_pow9_mod27 : psMod 27 (borweinA ^ 9) 1 := by
  rw [borweinA_eq_one_add_six_S]
  have h3 : psMod 3 (1 + 6 * borweinS) 1 := by
    intro d
    rw [map_add, show (1 : PowerSeries ℤ).coeff d + (6 * borweinS).coeff d - (1 : PowerSeries ℤ).coeff d =
      (PowerSeries.C 6 * borweinS).coeff d by simp, PowerSeries.coeff_C_mul]
    exact ⟨2 * borweinS.coeff d, by ring⟩
  have h9 : psMod 9 ((1 + 6 * borweinS) ^ 3) 1 := by
    simpa [one_pow] using psMod_cube_of_mod3 h3
  obtain ⟨r, hr⟩ := psMod_exists_sub h9
  simp only [Int.cast_ofNat] at hr
  rw [show (1 + 6 * borweinS) ^ 9 = ((1 + 6 * borweinS) ^ 3) ^ 3 by ring, hr]
  intro d
  have hexp : (1 + 9 * r) ^ 3 - 1 = PowerSeries.C 27 * (r + 9 * r ^ 2 + 27 * r ^ 3) := by
    simp; ring
  rw [← map_sub, hexp, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 27 _

lemma borweinA_pow4_mod27 : psMod 27 (borweinA ^ 4) (1 - 3 * borweinS) := by
  rw [borweinA_eq_one_add_six_S]
  intro d
  have hexp : (1 + 6 * borweinS) ^ 4 - (1 - 3 * borweinS) =
      PowerSeries.C 27 * (borweinS + 8 * borweinS ^ 2 + 32 * borweinS ^ 3 + 48 * borweinS ^ 4) := by
    simp; ring
  rw [← map_sub, hexp, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 27 _

lemma borweinA_pow8_mod27 : psMod 27 (borweinA ^ 8) (1 - 6 * borweinS + 9 * borweinS ^ 2) := by
  have h := psMod_pow borweinA_pow4_mod27 2
  rw [← pow_mul] at h
  have h2 : (1 - 3 * borweinS) ^ 2 = 1 - 6 * borweinS + 9 * borweinS ^ 2 := by ring
  rw [h2] at h; exact h

lemma fk3_cube_mod27 : psMod 27 (fk 3 ^ 3) (fk 1 ^ 9 * borweinA ^ 6) := by
  have h1 := psMod_fk3_cube_J0_cube
  rw [← borweinA_mul_fk1, mul_pow] at h1
  have h2 := psMod_mul_right (borweinA ^ 6) h1
  have h3 : psMod 27 (fk 3 ^ 3 * (borweinA ^ 3 * fk 1 ^ 3) * borweinA ^ 6)
      (fk 3 ^ 3 * fk 1 ^ 3) := by
    have : fk 3 ^ 3 * (borweinA ^ 3 * fk 1 ^ 3) * borweinA ^ 6 =
        fk 3 ^ 3 * fk 1 ^ 3 * borweinA ^ 9 := by ring
    rw [this]
    simpa [mul_one] using psMod_mul_left (fk 3 ^ 3 * fk 1 ^ 3) borweinA_pow9_mod27
  have h4 := psMod_trans (psMod_symm h3) h2
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 3) (coeff_zero_pow_eq_one (fk_coeff_zero 1) 3)
  have h5 : fk 1 ^ 12 * borweinA ^ 6 = fk 1 ^ 9 * borweinA ^ 6 * fk 1 ^ 3 := by ring
  rw [← h5]; exact h4

lemma fk6_cube_mod27 : psMod 27 (fk 6 ^ 3) (fk 2 ^ 9 * substPow 2 borweinA ^ 6) := by
  have h := psMod_substPow 2 fk3_cube_mod27
  rw [substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_pow (by omega)] at h
  exact h


lemma extract2_0_fk1_pow4_eq :
    extract2 0 (fk 1 ^ 4) = fk 2 ^ 10 * psInv (fk 1) ^ 2 * psInv (fk 4) ^ 4 := by
  have h := extract2_0_fk1_pow4
  calc extract2 0 (fk 1 ^ 4)
      = extract2 0 (fk 1 ^ 4) * (fk 1 * psInv (fk 1)) ^ 2 * (fk 4 * psInv (fk 4)) ^ 4 := by
        rw [fk_mul_inv 1, fk_mul_inv 4]; ring
    _ = (extract2 0 (fk 1 ^ 4) * fk 1 ^ 2 * fk 4 ^ 4) * psInv (fk 1) ^ 2 * psInv (fk 4) ^ 4 := by ring
    _ = fk 2 ^ 10 * psInv (fk 1) ^ 2 * psInv (fk 4) ^ 4 := by rw [h]

lemma extract2_1_fk1_pow4_eq :
    extract2 1 (fk 1 ^ 4) = -4 * fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2 := by
  have h := extract2_1_fk1_pow4
  calc extract2 1 (fk 1 ^ 4)
      = extract2 1 (fk 1 ^ 4) * (fk 2 * psInv (fk 2)) ^ 2 := by rw [fk_mul_inv 2]; ring
    _ = (extract2 1 (fk 1 ^ 4) * fk 2 ^ 2) * psInv (fk 2) ^ 2 := by ring
    _ = -4 * fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2 := by rw [h]

lemma psInv_fk1_eq : psInv (fk 1) = substNeg (fk 1) * fk 4 * psInv (fk 2) ^ 3 := by
  have h := fk1_mul_substNeg_fk1
  calc psInv (fk 1)
      = psInv (fk 1) * (fk 2 * psInv (fk 2)) ^ 3 := by rw [fk_mul_inv 2]; ring
    _ = psInv (fk 1) * fk 2 ^ 3 * psInv (fk 2) ^ 3 := by ring
    _ = psInv (fk 1) * (fk 1 * substNeg (fk 1) * fk 4) * psInv (fk 2) ^ 3 := by rw [← h]
    _ = (psInv (fk 1) * fk 1) * substNeg (fk 1) * fk 4 * psInv (fk 2) ^ 3 := by ring
    _ = substNeg (fk 1) * fk 4 * psInv (fk 2) ^ 3 := by rw [psInv_fk_mul 1, one_mul]

lemma psInv_fk1_pow4_eq :
    psInv (fk 1) ^ 4 = substPow 2 (fk 2 ^ 4 * psInv (fk 1) ^ 12) * substNeg (fk 1 ^ 4) := by
  have hs : substPow 2 (fk 2 ^ 4 * psInv (fk 1) ^ 12) = fk 4 ^ 4 * psInv (fk 2) ^ 12 := by
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_psInv_fk (by omega) (by omega)]
  rw [hs, psInv_fk1_eq, substNeg_pow]; ring

lemma extract2_0_psInv_fk1_pow4 :
    extract2 0 (psInv (fk 1) ^ 4) = fk 2 ^ 14 * psInv (fk 1) ^ 14 * psInv (fk 4) ^ 4 := by
  rw [psInv_fk1_pow4_eq, extract2_substPow2_mul (by omega), extract2_0_substNeg, extract2_0_fk1_pow4_eq]
  ring

lemma extract2_1_psInv_fk1_pow4 :
    extract2 1 (psInv (fk 1) ^ 4) = 4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10 := by
  rw [psInv_fk1_pow4_eq, extract2_substPow2_mul (by omega), extract2_1_substNeg, extract2_1_fk1_pow4_eq]
  have hinv : fk 2 ^ 4 * psInv (fk 2) ^ 2 = fk 2 ^ 2 := by
    calc fk 2 ^ 4 * psInv (fk 2) ^ 2 = fk 2 ^ 2 * (fk 2 * psInv (fk 2)) ^ 2 := by ring
      _ = fk 2 ^ 2 := by rw [fk_mul_inv 2]; ring
  have hinv1 : psInv (fk 1) ^ 12 * fk 1 ^ 2 = psInv (fk 1) ^ 10 := by
    calc psInv (fk 1) ^ 12 * fk 1 ^ 2 = psInv (fk 1) ^ 10 * (psInv (fk 1) * fk 1) ^ 2 := by ring
      _ = psInv (fk 1) ^ 10 := by rw [psInv_fk_mul 1]; ring
  calc fk 2 ^ 4 * psInv (fk 1) ^ 12 * -(-4 * fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2)
      = 4 * (fk 2 ^ 4 * psInv (fk 2) ^ 2) * fk 4 ^ 4 * (psInv (fk 1) ^ 12 * fk 1 ^ 2) := by ring
    _ = 4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10 := by rw [hinv, hinv1]

/-! Step 4: The three mod-9 identities (L1, L2, L3) -/

lemma W_mul_fk1_fk3 : (psi * substPow 3 psi) * (fk 1 * fk 3) = fk 2 ^ 2 * fk 6 ^ 2 := by
  have h1 := fk2_sq_eq_fk1_mul_psi
  have h3 := congr_arg (substPow 3) h1
  rw [substPow_pow (by omega), substPow_mul (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at h3
  calc (psi * substPow 3 psi) * (fk 1 * fk 3)
      = (fk 1 * psi) * (fk 3 * substPow 3 psi) := by ring
    _ = fk 2 ^ 2 * fk 6 ^ 2 := by rw [← h1, ← h3]

lemma L1_mod9 :
    psMod 9 (fk 1 ^ 10 * psInv (fk 2) ^ 4 * (psi * substPow 3 psi))
      (fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2) := by
  have h1 : fk 1 ^ 10 * psInv (fk 2) ^ 4 * (psi * substPow 3 psi) =
      fk 1 ^ 9 * psInv (fk 3) * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by
    have hW : psi * substPow 3 psi = fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) := by
      calc psi * substPow 3 psi
          = (psi * substPow 3 psi) * (fk 1 * psInv (fk 1)) * (fk 3 * psInv (fk 3)) := by
            rw [fk_mul_inv 1, fk_mul_inv 3]; ring
        _ = ((psi * substPow 3 psi) * (fk 1 * fk 3)) * psInv (fk 1) * psInv (fk 3) := by ring
        _ = fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) := by rw [W_mul_fk1_fk3]
    rw [hW]
    have h1i : fk 1 ^ 10 * psInv (fk 1) = fk 1 ^ 9 := by
      calc fk 1 ^ 10 * psInv (fk 1) = fk 1 ^ 9 * (fk 1 * psInv (fk 1)) := by ring
        _ = fk 1 ^ 9 := by rw [fk_mul_inv 1, mul_one]
    have h2i : psInv (fk 2) ^ 4 * fk 2 ^ 2 = psInv (fk 2) ^ 2 := by
      calc psInv (fk 2) ^ 4 * fk 2 ^ 2 = psInv (fk 2) ^ 2 * (psInv (fk 2) * fk 2) ^ 2 := by ring
        _ = psInv (fk 2) ^ 2 := by rw [psInv_fk_mul 2]; ring
    calc fk 1 ^ 10 * psInv (fk 2) ^ 4 * (fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3))
        = (fk 1 ^ 10 * psInv (fk 1)) * (psInv (fk 2) ^ 4 * fk 2 ^ 2) * psInv (fk 3) * fk 6 ^ 2 := by ring
      _ = fk 1 ^ 9 * psInv (fk 3) * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by rw [h1i, h2i]; ring
  rw [h1]
  have hf9 : psMod 9 (fk 1 ^ 9) (fk 3 ^ 3) := by
    simpa [← pow_mul] using psMod_cube_of_mod3 (psMod_fk_cube (k := 1) (by omega))
  have h2 := psMod_mul_right (psInv (fk 3) * fk 6 ^ 2 * psInv (fk 2) ^ 2) hf9
  have hr : fk 3 ^ 3 * (psInv (fk 3) * fk 6 ^ 2 * psInv (fk 2) ^ 2) =
      fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by
    calc fk 3 ^ 3 * (psInv (fk 3) * fk 6 ^ 2 * psInv (fk 2) ^ 2)
        = fk 3 ^ 2 * (fk 3 * psInv (fk 3)) * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by ring
      _ = fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by rw [fk_mul_inv 3, mul_one]
  rw [hr] at h2
  simpa [mul_assoc] using h2

lemma extract2_0_fk1_cube_div_fk3_mod9 :
    psMod 9 (fk 2 ^ 6 * extract2 0 (fk 1 ^ 3 * psInv (fk 3))) (fk 6 ^ 2) := by
  let A := fk 1 ^ 3 * psInv (fk 3)
  have hA3 : psMod 3 A 1 := by
    have h := psMod_mul_right (psInv (fk 3)) (psMod_fk_cube (k := 1) (by omega))
    simpa [A, fk_mul_inv 3] using h
  obtain ⟨h, hA_eq⟩ := psMod_exists_sub hA3
  simp only [Int.cast_ofNat] at hA_eq
  have hAA1 : psMod 9 (A * substNeg A) (2 * substPow 2 (extract2 0 A) - 1) := by
    have hsum : h + substNeg h = 2 * substPow 2 (extract2 0 h) := by
      have h1 := ps_eq_substPow2_extract2 h
      have h2 := substNeg_eq_substPow2_extract2 h
      calc h + substNeg h
          = (substPow 2 (extract2 0 h) + PowerSeries.X * substPow 2 (extract2 1 h)) +
            (substPow 2 (extract2 0 h) - PowerSeries.X * substPow 2 (extract2 1 h)) := by rw [← h1, ← h2]
        _ = 2 * substPow 2 (extract2 0 h) := by ring
    have h0A : extract2 0 A = 1 + 3 * extract2 0 h := by
      rw [hA_eq, extract2_add, show (3 : PowerSeries ℤ) * h = PowerSeries.C 3 * h by simp,
        extract2_C_mul]
      have h01 : extract2 0 (1 : PowerSeries ℤ) = 1 := by
        ext d; rw [extract2_coeff, add_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
        by_cases hd : d = 0 <;> simp [hd]
      rw [h01]; simp
    rw [h0A, substPow_add, substPow_one (by omega),
      show (3 : PowerSeries ℤ) * extract2 0 h = PowerSeries.C 3 * extract2 0 h by simp,
      substPow_mul (by omega), substPow_C (by omega)]
    rw [hA_eq, substNeg_add, substNeg_one,
      show substNeg ((3 : PowerSeries ℤ) * h) = 3 * substNeg h by
        ext d; rw [C_three_mul, C_three_mul, substNeg_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, substNeg_coeff]; ring]
    intro d
    have hexp : (1 + 3 * h) * (1 + 3 * substNeg h) -
        (2 * (1 + PowerSeries.C 3 * substPow 2 (extract2 0 h)) - 1) =
        PowerSeries.C 9 * (h * substNeg h) := by
      simp only [map_ofNat]
      calc (1 + 3 * h) * (1 + 3 * substNeg h) - (2 * (1 + 3 * substPow 2 (extract2 0 h)) - 1)
          = 3 * (h + substNeg h) - 6 * substPow 2 (extract2 0 h) + 9 * (h * substNeg h) := by ring
        _ = 3 * (2 * substPow 2 (extract2 0 h)) - 6 * substPow 2 (extract2 0 h) + 9 * (h * substNeg h) := by rw [hsum]
        _ = 9 * (h * substNeg h) := by ring
    rw [← map_sub, hexp, PowerSeries.coeff_C_mul]
    exact dvd_mul_right 9 _
  have hAA2 : psMod 9 (A * substNeg A) (substPow 2 (fk 6 * psInv (fk 2) ^ 3)) := by
    have hfk3neg : fk 3 * substNeg (fk 3) * fk 12 = fk 6 ^ 3 := by
      have h := congr_arg (substPow 3) fk1_mul_substNeg_fk1
      have hsn : substPow 3 (substNeg (fk 1)) = substNeg (fk 3) := by
        ext d; rw [substPow_coeff, substNeg_coeff]
        by_cases h3 : 3 ∣ d
        · rw [ite_eq_left h3, substNeg_coeff]
          obtain ⟨m, rfl⟩ := h3
          rw [show 3 * m / 3 = m by omega, ← substPow_fk (k := 3) (a := 1) (by omega) (by omega),
            substPow_coeff_mul (by omega)]
          have : (-1 : ℤ) ^ (3 * m) = (-1 : ℤ) ^ m := by
            rw [pow_mul]; norm_num
          rw [this]
        · rw [ite_eq_right h3, ← substPow_fk (k := 3) (a := 1) (by omega) (by omega),
            substNeg_coeff, substPow_coeff, ite_eq_right h3, mul_zero]
      rw [substPow_mul (by omega), substPow_mul (by omega), substPow_fk (by omega) (by omega),
        hsn, substPow_fk (by omega) (by omega), substPow_pow (by omega),
        substPow_fk (by omega) (by omega)] at h
      exact h
    have hexact : A * substNeg A = fk 2 ^ 9 * psInv (fk 6) ^ 3 * (fk 12 * psInv (fk 4) ^ 3) := by
      have h1 : fk 1 * substNeg (fk 1) = fk 2 ^ 3 * psInv (fk 4) := by
        calc fk 1 * substNeg (fk 1)
            = (fk 1 * substNeg (fk 1) * fk 4) * psInv (fk 4) := by rw [mul_assoc, fk_mul_inv 4, mul_one]
          _ = fk 2 ^ 3 * psInv (fk 4) := by rw [fk1_mul_substNeg_fk1]
      have h3 : psInv (fk 3) * substNeg (psInv (fk 3)) = fk 12 * psInv (fk 6) ^ 3 := by
        rw [substNeg_psInv (fk_coeff_zero 3)]
        have h0 : (substNeg (fk 3)).coeff 0 = 1 := by rw [substNeg_coeff]; simp [fk_coeff_zero]
        apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 3 * substNeg (fk 3))
          (coeff_zero_mul_eq_one (fk_coeff_zero 3) h0)
        calc fk 3 * substNeg (fk 3) * (psInv (fk 3) * psInv (substNeg (fk 3)))
            = (fk 3 * psInv (fk 3)) * (substNeg (fk 3) * psInv (substNeg (fk 3))) := by ring
          _ = 1 := by rw [fk_mul_inv 3, mul_psInv h0, mul_one]
          _ = (fk 6 * psInv (fk 6)) ^ 3 := by rw [fk_mul_inv 6, one_pow]
          _ = fk 6 ^ 3 * psInv (fk 6) ^ 3 := by ring
          _ = (fk 3 * substNeg (fk 3) * fk 12) * psInv (fk 6) ^ 3 := by rw [hfk3neg]
          _ = fk 3 * substNeg (fk 3) * (fk 12 * psInv (fk 6) ^ 3) := by ring
      dsimp only [A]
      rw [substNeg_mul, substNeg_pow]
      calc fk 1 ^ 3 * psInv (fk 3) * (substNeg (fk 1) ^ 3 * substNeg (psInv (fk 3)))
          = (fk 1 * substNeg (fk 1)) ^ 3 * (psInv (fk 3) * substNeg (psInv (fk 3))) := by ring
        _ = (fk 2 ^ 3 * psInv (fk 4)) ^ 3 * (fk 12 * psInv (fk 6) ^ 3) := by rw [h1, h3]
        _ = fk 2 ^ 9 * psInv (fk 6) ^ 3 * (fk 12 * psInv (fk 4) ^ 3) := by ring
    rw [hexact]
    have hf29 : psMod 9 (fk 2 ^ 9) (fk 6 ^ 3) := by
      simpa [← pow_mul] using psMod_cube_of_mod3 (psMod_fk_cube (k := 2) (by omega))
    have hmul := psMod_mul_right (psInv (fk 6) ^ 3 * (fk 12 * psInv (fk 4) ^ 3)) hf29
    have hr : fk 6 ^ 3 * (psInv (fk 6) ^ 3 * (fk 12 * psInv (fk 4) ^ 3)) =
        substPow 2 (fk 6 * psInv (fk 2) ^ 3) := by
      rw [substPow_mul (by omega), substPow_fk (by omega) (by omega),
        substPow_pow (by omega), substPow_psInv_fk (by omega) (by omega)]
      calc fk 6 ^ 3 * (psInv (fk 6) ^ 3 * (fk 12 * psInv (fk 4) ^ 3))
          = (fk 6 * psInv (fk 6)) ^ 3 * (fk 12 * psInv (fk 4) ^ 3) := by ring
        _ = fk 12 * psInv (fk 4) ^ 3 := by rw [fk_mul_inv 6]; ring
    rw [hr] at hmul; simpa [mul_assoc] using hmul
  have h2A : psMod 9 (2 * extract2 0 A - 1) (fk 6 * psInv (fk 2) ^ 3) := by
    apply psMod_substPow_inj (k := 2) (by omega)
    rw [substPow_sub, substPow_one (by omega),
      show (2 : PowerSeries ℤ) * extract2 0 A = PowerSeries.C 2 * extract2 0 A by simp,
      substPow_mul (by omega), substPow_C (by omega)]
    simpa using psMod_trans (psMod_symm hAA1) hAA2
  have hB3 : psMod 3 (fk 6 * psInv (fk 2) ^ 3) 1 := by
    have h := psMod_mul_right (psInv (fk 2) ^ 3) (psMod_symm (psMod_fk_cube (k := 2) (by omega)))
    have hr : fk 2 ^ 3 * psInv (fk 2) ^ 3 = 1 := by
      rw [← mul_pow, fk_mul_inv 2, one_pow]
    rw [hr] at h; exact h
  obtain ⟨r, hB_eq⟩ := psMod_exists_sub hB3
  simp only [Int.cast_ofNat] at hB_eq
  have hEA : psMod 9 (extract2 0 A) ((fk 6 * psInv (fk 2) ^ 3) ^ 2) := by
    rw [hB_eq] at h2A ⊢
    intro d
    have hd := h2A d
    have h1 : (9 : ℤ) ∣ (2 * (extract2 0 A).coeff d - 2 * (1 : PowerSeries ℤ).coeff d - 3 * r.coeff d) := by
      have hre : (2 * extract2 0 A - 1).coeff d - (1 + 3 * r).coeff d =
          2 * (extract2 0 A).coeff d - 2 * (1 : PowerSeries ℤ).coeff d - 3 * r.coeff d := by
        rw [show (2 : PowerSeries ℤ) * extract2 0 A = PowerSeries.C 2 * extract2 0 A by simp,
          show (3 : PowerSeries ℤ) * r = PowerSeries.C 3 * r by simp]
        simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
        ring
      rw [← hre]; exact hd
    have hgoal : (extract2 0 A).coeff d - ((1 + 3 * r) ^ 2).coeff d =
        (extract2 0 A).coeff d - (1 : PowerSeries ℤ).coeff d - 6 * r.coeff d - 9 * (r ^ 2).coeff d := by
      have : (1 + 3 * r) ^ 2 = 1 + PowerSeries.C 6 * r + PowerSeries.C 9 * r ^ 2 := by simp; ring
      rw [this]; simp only [map_add, PowerSeries.coeff_C_mul]; ring
    rw [hgoal]
    obtain ⟨q, hq⟩ := h1
    refine ⟨5 * q - (r ^ 2).coeff d - ((extract2 0 A).coeff d - (1 : PowerSeries ℤ).coeff d - r.coeff d), ?_⟩
    linarith
  have hmul := psMod_mul_left (fk 2 ^ 6) hEA
  have hr2 : fk 2 ^ 6 * (fk 6 * psInv (fk 2) ^ 3) ^ 2 = fk 6 ^ 2 := by
    calc fk 2 ^ 6 * (fk 6 * psInv (fk 2) ^ 3) ^ 2
        = fk 6 ^ 2 * (fk 2 * psInv (fk 2)) ^ 6 := by ring
      _ = fk 6 ^ 2 := by rw [fk_mul_inv 2]; ring
  rw [hr2] at hmul; exact hmul

lemma L2_mod9 :
    psMod 9 (fk 2 ^ 4 * psInv (fk 1) ^ 2 * extract2 0 (fk 1 ^ 4 * (psi * substPow 3 psi)))
      (fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2) := by
  have hW : fk 1 ^ 4 * (psi * substPow 3 psi) =
      substPow 2 (fk 1 ^ 2 * fk 3 ^ 2) * (fk 1 ^ 3 * psInv (fk 3)) := by
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
    calc fk 1 ^ 4 * (psi * substPow 3 psi)
        = fk 1 ^ 4 * (psi * substPow 3 psi) * (fk 3 * psInv (fk 3)) := by rw [fk_mul_inv 3, mul_one]
      _ = fk 1 ^ 3 * ((psi * substPow 3 psi) * (fk 1 * fk 3)) * psInv (fk 3) := by ring
      _ = fk 1 ^ 3 * (fk 2 ^ 2 * fk 6 ^ 2) * psInv (fk 3) := by rw [W_mul_fk1_fk3]
      _ = fk 2 ^ 2 * fk 6 ^ 2 * (fk 1 ^ 3 * psInv (fk 3)) := by ring
  rw [hW, extract2_substPow2_mul (by omega)]
  have hsimp : fk 2 ^ 4 * psInv (fk 1) ^ 2 * (fk 1 ^ 2 * fk 3 ^ 2 * extract2 0 (fk 1 ^ 3 * psInv (fk 3))) =
      fk 3 ^ 2 * psInv (fk 2) ^ 2 * (fk 2 ^ 6 * extract2 0 (fk 1 ^ 3 * psInv (fk 3))) := by
    have h1 : psInv (fk 1) ^ 2 * fk 1 ^ 2 = 1 := by rw [← mul_pow, psInv_fk_mul 1, one_pow]
    have h2 : psInv (fk 2) ^ 2 * fk 2 ^ 6 = fk 2 ^ 4 := by
      calc psInv (fk 2) ^ 2 * fk 2 ^ 6 = (psInv (fk 2) * fk 2) ^ 2 * fk 2 ^ 4 := by ring
        _ = fk 2 ^ 4 := by rw [psInv_fk_mul 2]; ring
    calc fk 2 ^ 4 * psInv (fk 1) ^ 2 * (fk 1 ^ 2 * fk 3 ^ 2 * extract2 0 (fk 1 ^ 3 * psInv (fk 3)))
        = fk 2 ^ 4 * (psInv (fk 1) ^ 2 * fk 1 ^ 2) * fk 3 ^ 2 * extract2 0 (fk 1 ^ 3 * psInv (fk 3)) := by ring
      _ = fk 2 ^ 4 * fk 3 ^ 2 * extract2 0 (fk 1 ^ 3 * psInv (fk 3)) := by rw [h1, mul_one]
      _ = (psInv (fk 2) ^ 2 * fk 2 ^ 6) * fk 3 ^ 2 * extract2 0 (fk 1 ^ 3 * psInv (fk 3)) := by rw [h2]
      _ = fk 3 ^ 2 * psInv (fk 2) ^ 2 * (fk 2 ^ 6 * extract2 0 (fk 1 ^ 3 * psInv (fk 3))) := by ring
  rw [hsimp]
  have h := psMod_mul_left (fk 3 ^ 2 * psInv (fk 2) ^ 2) extract2_0_fk1_cube_div_fk3_mod9
  have hr : fk 3 ^ 2 * psInv (fk 2) ^ 2 * fk 6 ^ 2 = fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by ring
  rw [hr] at h; exact h

lemma L3_mod9 :
    psMod 9 (fk 1 ^ 2 * fk 2 ^ 4 * extract2 0 (fk 1 ^ 8))
      (fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2) := by
  have hf8 : psMod 9 (fk 1 ^ 8) c0div3 := by
    have hf9 : psMod 9 (fk 1 ^ 9) (fk 3 ^ 3) := by
      simpa [← pow_mul] using psMod_cube_of_mod3 (psMod_fk_cube (k := 1) (by omega))
    apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1) (fk_coeff_zero 1)
    rw [c0div3_mul_fk1]; simpa [pow_succ] using hf9
  have he8 : psMod 9 (extract2 0 (fk 1 ^ 8)) (psi * psi0) := by
    rw [← extract2_0_c0div3]; exact extract2_psMod hf8
  have hmul := psMod_mul_left (fk 1 ^ 2 * fk 2 ^ 4) he8
  have hr : fk 1 ^ 2 * fk 2 ^ 4 * (psi * psi0) = fk 2 ^ 7 * fk 3 ^ 2 * psInv (fk 6) := by
    have h1 := fk2_sq_eq_fk1_mul_psi
    have h2 := fk1_fk6_psi0_eq_fk2_fk3_sq
    calc fk 1 ^ 2 * fk 2 ^ 4 * (psi * psi0)
        = fk 1 ^ 2 * fk 2 ^ 4 * (psi * psi0) * (fk 6 * psInv (fk 6)) := by rw [fk_mul_inv 6, mul_one]
      _ = fk 2 ^ 4 * (fk 1 * psi) * (fk 1 * fk 6 * psi0) * psInv (fk 6) := by ring
      _ = fk 2 ^ 4 * fk 2 ^ 2 * (fk 2 * fk 3 ^ 2) * psInv (fk 6) := by rw [← h1, h2]
      _ = fk 2 ^ 7 * fk 3 ^ 2 * psInv (fk 6) := by ring
  rw [hr] at hmul
  have hf29 : psMod 9 (fk 2 ^ 9) (fk 6 ^ 3) := by
    simpa [← pow_mul] using psMod_cube_of_mod3 (psMod_fk_cube (k := 2) (by omega))
  have h2 := psMod_mul_right (fk 3 ^ 2 * psInv (fk 6) * psInv (fk 2) ^ 2) hf29
  have hL : fk 2 ^ 9 * (fk 3 ^ 2 * psInv (fk 6) * psInv (fk 2) ^ 2) =
      fk 2 ^ 7 * fk 3 ^ 2 * psInv (fk 6) := by
    calc fk 2 ^ 9 * (fk 3 ^ 2 * psInv (fk 6) * psInv (fk 2) ^ 2)
        = fk 2 ^ 7 * (fk 2 * psInv (fk 2)) ^ 2 * fk 3 ^ 2 * psInv (fk 6) := by ring
      _ = fk 2 ^ 7 * fk 3 ^ 2 * psInv (fk 6) := by rw [fk_mul_inv 2]; ring
  have hR : fk 6 ^ 3 * (fk 3 ^ 2 * psInv (fk 6) * psInv (fk 2) ^ 2) =
      fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by
    calc fk 6 ^ 3 * (fk 3 ^ 2 * psInv (fk 6) * psInv (fk 2) ^ 2)
        = fk 3 ^ 2 * fk 6 ^ 2 * (fk 6 * psInv (fk 6)) * psInv (fk 2) ^ 2 := by ring
      _ = fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2 := by rw [fk_mul_inv 6]; ring
  rw [hL, hR] at h2
  exact psMod_trans hmul h2

/-! Step 5: Mod-3 identities for `fk 1 ^ 4 * W`, `r4`, and the final mod-3 cancellation -/

lemma fk1_pow4_W_mod3 : psMod 3 (fk 1 ^ 4 * (psi * substPow 3 psi)) (fk 2 ^ 8) := by
  have h1 : fk 1 ^ 4 * (psi * substPow 3 psi) = fk 1 ^ 3 * psInv (fk 3) * fk 2 ^ 2 * fk 6 ^ 2 := by
    calc fk 1 ^ 4 * (psi * substPow 3 psi)
        = fk 1 ^ 4 * (psi * substPow 3 psi) * (fk 3 * psInv (fk 3)) := by rw [fk_mul_inv 3, mul_one]
      _ = fk 1 ^ 3 * ((psi * substPow 3 psi) * (fk 1 * fk 3)) * psInv (fk 3) := by ring
      _ = fk 1 ^ 3 * (fk 2 ^ 2 * fk 6 ^ 2) * psInv (fk 3) := by rw [W_mul_fk1_fk3]
      _ = fk 1 ^ 3 * psInv (fk 3) * fk 2 ^ 2 * fk 6 ^ 2 := by ring
  rw [h1]
  have hf3 : psMod 3 (fk 1 ^ 3 * psInv (fk 3)) 1 := by
    simpa [fk_mul_inv 3] using psMod_mul_right (psInv (fk 3)) (psMod_fk_cube (k := 1) (by omega))
  have hf6 : psMod 3 (fk 6 ^ 2) (fk 2 ^ 6) := by
    simpa [← pow_mul] using psMod_pow (psMod_symm (psMod_fk_cube (k := 2) (by omega))) 2
  have hm := psMod_mul (psMod_mul_right (fk 2 ^ 2) hf3) hf6
  have hr : 1 * fk 2 ^ 2 * fk 2 ^ 6 = fk 2 ^ 8 := by ring
  rw [hr] at hm; exact hm

lemma extract2_0_fk1_pow4_W_mod3 :
    psMod 3 (extract2 0 (fk 1 ^ 4 * (psi * substPow 3 psi))) (fk 1 ^ 8) := by
  have h := extract2_psMod (r := 0) fk1_pow4_W_mod3
  have hs : fk 2 ^ 8 = substPow 2 (fk 1 ^ 8) := by
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  rw [hs, extract2_0_substPow2] at h; exact h

lemma extract2_1_fk1_pow4_W_mod3 :
    psMod 3 (extract2 1 (fk 1 ^ 4 * (psi * substPow 3 psi))) 0 := by
  have h := extract2_psMod (r := 1) fk1_pow4_W_mod3
  have hs : fk 2 ^ 8 = substPow 2 (fk 1 ^ 8) := by
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  rw [hs, extract2_1_substPow2] at h; exact h

lemma extract2_0_fk1_pow8_eq :
    extract2 0 (fk 1 ^ 4) ^ 2 + PowerSeries.X * extract2 1 (fk 1 ^ 4) ^ 2 = extract2 0 (fk 1 ^ 8) := by
  let E4 := extract2 0 (fk 1 ^ 4)
  let O4 := extract2 1 (fk 1 ^ 4)
  have hf4 : fk 1 ^ 4 = substPow 2 E4 + PowerSeries.X * substPow 2 O4 :=
    ps_eq_substPow2_extract2 (fk 1 ^ 4)
  have h8 : fk 1 ^ 8 = substPow 2 (E4 ^ 2 + PowerSeries.X * O4 ^ 2) +
      PowerSeries.X * substPow 2 (2 * E4 * O4) := by
    rw [show fk 1 ^ 8 = (fk 1 ^ 4) ^ 2 by ring, hf4,
      substPow_add, substPow_pow (by omega), substPow_mul (by omega),
      substPow_X (by omega), substPow_pow (by omega),
      show (2 : PowerSeries ℤ) * E4 * O4 = PowerSeries.C 2 * (E4 * O4) by simp; ring,
      substPow_mul (by omega), substPow_C (by omega), substPow_mul (by omega)]
    simp; ring
  have h := congr_arg (extract2 0) h8
  rw [extract2_add, extract2_0_substPow2, extract2_0_X_mul, extract2_1_substPow2, mul_zero, add_zero] at h
  exact h.symm

lemma extract2_1_fk1_pow4_mod3 :
    psMod 3 (extract2 1 (fk 1 ^ 4)) (-fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2) := by
  rw [extract2_1_fk1_pow4_eq]
  intro d
  have hexp : -4 * fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2 -
      (-fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2) =
      PowerSeries.C (-3) * (fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2) := by simp; ring
  rw [← map_sub, hexp, PowerSeries.coeff_C_mul]
  exact ⟨-(fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2).coeff d, by ring⟩

lemma psMod3_add_cube (a b : PowerSeries ℤ) :
    psMod 3 ((a + b) ^ 3) (a ^ 3 + b ^ 3) := by
  intro d
  have hexp : (a + b) ^ 3 - (a ^ 3 + b ^ 3) = PowerSeries.C 3 * (a * b * (a + b)) := by simp; ring
  rw [← map_sub, hexp, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _

lemma fk1_pow12_mod3 :
    psMod 3 (fk 1 ^ 12)
      (substPow 2 (extract2 0 (fk 1 ^ 4) ^ 3) +
       PowerSeries.X ^ 3 * substPow 2 (extract2 1 (fk 1 ^ 4) ^ 3)) := by
  have hf4 := ps_eq_substPow2_extract2 (fk 1 ^ 4)
  have h := psMod3_add_cube (substPow 2 (extract2 0 (fk 1 ^ 4))) (PowerSeries.X * substPow 2 (extract2 1 (fk 1 ^ 4)))
  rw [← hf4, show (fk 1 ^ 4) ^ 3 = fk 1 ^ 12 by rw [← pow_mul]] at h
  rw [← substPow_pow (k := 2) (by omega), mul_pow, ← substPow_pow (k := 2) (by omega)] at h
  exact h

lemma extract2_1_fk1_pow16_alg (E4 O4 : PowerSeries ℤ)
    (hf4 : fk 1 ^ 4 = substPow 2 E4 + PowerSeries.X * substPow 2 O4)
    (hf12 : psMod 3 (fk 1 ^ 12) (substPow 2 (E4 ^ 3) + PowerSeries.X ^ 3 * substPow 2 (O4 ^ 3))) :
    psMod 3 (extract2 1 (fk 1 ^ 16)) (E4 * O4 * (E4 ^ 2 + PowerSeries.X * O4 ^ 2)) := by
  have h16 : psMod 3 (fk 1 ^ 16)
      ((substPow 2 (E4 ^ 3) + PowerSeries.X ^ 3 * substPow 2 (O4 ^ 3)) *
       (substPow 2 E4 + PowerSeries.X * substPow 2 O4)) := by
    rw [show fk 1 ^ 16 = fk 1 ^ 12 * fk 1 ^ 4 by rw [← pow_add], hf4]
    exact psMod_mul_right _ hf12
  have h := extract2_psMod (r := 1) h16
  have hexp : (substPow 2 (E4 ^ 3) + PowerSeries.X ^ 3 * substPow 2 (O4 ^ 3)) *
      (substPow 2 E4 + PowerSeries.X * substPow 2 O4) =
      substPow 2 (E4 ^ 4) + PowerSeries.X * substPow 2 (E4 ^ 3 * O4) +
      PowerSeries.X * substPow 2 (PowerSeries.X * E4 * O4 ^ 3) +
      substPow 2 (PowerSeries.X ^ 2 * O4 ^ 4) := by
    simp only [substPow_mul (by omega : 0 < 2), substPow_pow (by omega : 0 < 2),
      substPow_X (by omega : 0 < 2), substPow_X_pow (by omega : 0 < 2)]
    ring
  rw [hexp, extract2_add, extract2_add, extract2_add, extract2_1_substPow2, extract2_1_substPow2,
    extract2_1_X_mul, extract2_1_X_mul, extract2_0_substPow2, extract2_0_substPow2,
    zero_add, add_zero] at h
  have hr : E4 ^ 3 * O4 + PowerSeries.X * E4 * O4 ^ 3 = E4 * O4 * (E4 ^ 2 + PowerSeries.X * O4 ^ 2) := by ring
  rw [hr] at h; exact h

lemma E4_mul_O4_mod3 :
    psMod 3 (extract2 0 (fk 1 ^ 4) * extract2 1 (fk 1 ^ 4)) (-fk 2 ^ 8) := by
  have hm := psMod_mul_left (extract2 0 (fk 1 ^ 4)) extract2_1_fk1_pow4_mod3
  have hsimp : extract2 0 (fk 1 ^ 4) * (-fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2) = -fk 2 ^ 8 := by
    rw [extract2_0_fk1_pow4_eq]
    calc fk 2 ^ 10 * psInv (fk 1) ^ 2 * psInv (fk 4) ^ 4 * (-fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2)
        = -fk 2 ^ 8 * (fk 2 * psInv (fk 2)) ^ 2 * (psInv (fk 1) * fk 1) ^ 2 * (psInv (fk 4) * fk 4) ^ 4 := by ring
      _ = -fk 2 ^ 8 := by rw [fk_mul_inv 2, psInv_fk_mul 1, psInv_fk_mul 4]; ring
  rw [hsimp] at hm; exact hm

lemma E4_sq_add_X_O4_sq_mod3 :
    psMod 3 (extract2 0 (fk 1 ^ 4) ^ 2 + PowerSeries.X * extract2 1 (fk 1 ^ 4) ^ 2) (fk 1 ^ 4) := by
  rw [extract2_0_fk1_pow8_eq]
  have hL3 := psMod_of_dvd (by norm_num : (3 : ℤ) ∣ 9) L3_mod9
  have hf3 : psMod 3 (fk 3 ^ 2) (fk 1 ^ 6) := by
    have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 2
    rw [← pow_mul] at h; exact h
  have hf6 : psMod 3 (fk 6 ^ 2) (fk 2 ^ 6) := by
    have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 2) (by omega))) 2
    rw [← pow_mul] at h; exact h
  have hK3 : psMod 3 (fk 3 ^ 2 * fk 6 ^ 2 * psInv (fk 2) ^ 2) (fk 1 ^ 6 * fk 2 ^ 4) := by
    have hm := psMod_mul_right (psInv (fk 2) ^ 2) (psMod_mul hf3 hf6)
    have hr : fk 1 ^ 6 * fk 2 ^ 6 * psInv (fk 2) ^ 2 = fk 1 ^ 6 * fk 2 ^ 4 := by
      calc fk 1 ^ 6 * fk 2 ^ 6 * psInv (fk 2) ^ 2 = fk 1 ^ 6 * fk 2 ^ 4 * (fk 2 * psInv (fk 2)) ^ 2 := by ring
        _ = fk 1 ^ 6 * fk 2 ^ 4 := by rw [fk_mul_inv 2]; ring
    rw [hr] at hm; exact hm
  have h3 := psMod_trans hL3 hK3
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 2 * fk 2 ^ 4)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 2)
      (coeff_zero_pow_eq_one (fk_coeff_zero 2) 4))
  have hL : extract2 0 (fk 1 ^ 8) * (fk 1 ^ 2 * fk 2 ^ 4) = fk 1 ^ 2 * fk 2 ^ 4 * extract2 0 (fk 1 ^ 8) := by ring
  have hR : fk 1 ^ 4 * (fk 1 ^ 2 * fk 2 ^ 4) = fk 1 ^ 6 * fk 2 ^ 4 := by ring
  rw [hL, hR]; exact h3

lemma extract2_1_fk1_pow16_mod3 :
    psMod 3 (extract2 1 (fk 1 ^ 16)) (-fk 1 ^ 4 * fk 2 ^ 8) := by
  have h16' := extract2_1_fk1_pow16_alg (extract2 0 (fk 1 ^ 4)) (extract2 1 (fk 1 ^ 4))
    (ps_eq_substPow2_extract2 (fk 1 ^ 4)) fk1_pow12_mod3
  have hm := psMod_mul E4_mul_O4_mod3 E4_sq_add_X_O4_sq_mod3
  have hr : -fk 2 ^ 8 * fk 1 ^ 4 = -fk 1 ^ 4 * fk 2 ^ 8 := by ring
  rw [hr] at hm; exact psMod_trans h16' hm


lemma final_mod3_identity :
    psMod 3 (fk 1 ^ 24 - fk 1 ^ 8 * fk 2 ^ 8 + PowerSeries.X * fk 2 ^ 24) 0 := by
  have h1 := fk2_sq_eq_fk1_mul_psi
  have h3 : fk 3 * fk 18 * substPow 3 psi0 = fk 6 * fk 9 ^ 2 := by
    have h := congr_arg (substPow 3) fk1_fk6_psi0_eq_fk2_fk3_sq
    rw [substPow_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at h
    exact h
  have h9 : fk 9 * substPow 9 psi = fk 18 ^ 2 := by
    have h := congr_arg (substPow 9) h1
    rw [substPow_pow (by omega), substPow_mul (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at h
    exact h.symm
  have hex : fk 2 ^ 2 * fk 3 * fk 9 * fk 18 =
      fk 1 * fk 6 * fk 9 ^ 3 + PowerSeries.X * fk 1 * fk 3 * fk 18 ^ 3 := by
    have h := congr_arg (fun p => fk 1 * fk 3 * fk 9 * fk 18 * p) psi_dissect
    calc fk 2 ^ 2 * fk 3 * fk 9 * fk 18
        = (fk 1 * psi) * fk 3 * fk 9 * fk 18 := by rw [← h1]
      _ = fk 1 * fk 3 * fk 9 * fk 18 * psi := by ring
      _ = fk 1 * fk 3 * fk 9 * fk 18 * (substPow 3 psi0 + PowerSeries.X * substPow 9 psi) := h
      _ = fk 1 * fk 9 * (fk 3 * fk 18 * substPow 3 psi0) +
          PowerSeries.X * fk 1 * fk 3 * fk 18 * (fk 9 * substPow 9 psi) := by ring
      _ = fk 1 * fk 9 * (fk 6 * fk 9 ^ 2) + PowerSeries.X * fk 1 * fk 3 * fk 18 * fk 18 ^ 2 := by
          rw [h3, h9]
      _ = fk 1 * fk 6 * fk 9 ^ 3 + PowerSeries.X * fk 1 * fk 3 * fk 18 ^ 3 := by ring
  have hf3 : psMod 3 (fk 3) (fk 1 ^ 3) := psMod_symm (psMod_fk_cube (k := 1) (by omega))
  have hf6 : psMod 3 (fk 6) (fk 2 ^ 3) := psMod_symm (psMod_fk_cube (k := 2) (by omega))
  have hf9 : psMod 3 (fk 9) (fk 1 ^ 9) := by
    have h := psMod_symm (psMod_fk_cube (k := 3) (by omega))
    exact psMod_trans h (by simpa [← pow_mul] using psMod_pow hf3 3)
  have hf18 : psMod 3 (fk 18) (fk 2 ^ 9) := by
    have h := psMod_symm (psMod_fk_cube (k := 6) (by omega))
    exact psMod_trans h (by simpa [← pow_mul] using psMod_pow hf6 3)
  have hL : psMod 3 (fk 2 ^ 2 * fk 3 * fk 9 * fk 18) (fk 1 ^ 12 * fk 2 ^ 11) := by
    have hm := psMod_mul (psMod_mul (psMod_mul_left (fk 2 ^ 2) hf3) hf9) hf18
    have hr : fk 2 ^ 2 * fk 1 ^ 3 * fk 1 ^ 9 * fk 2 ^ 9 = fk 1 ^ 12 * fk 2 ^ 11 := by ring
    rw [hr] at hm; exact hm
  have hR1 : psMod 3 (fk 1 * fk 6 * fk 9 ^ 3) (fk 1 ^ 28 * fk 2 ^ 3) := by
    have hm := psMod_mul (psMod_mul_left (fk 1) hf6) (psMod_pow hf9 3)
    have hr : fk 1 * fk 2 ^ 3 * (fk 1 ^ 9) ^ 3 = fk 1 ^ 28 * fk 2 ^ 3 := by ring
    rw [hr] at hm; exact hm
  have hR2 : psMod 3 (PowerSeries.X * fk 1 * fk 3 * fk 18 ^ 3) (PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 27) := by
    have hm := psMod_mul (psMod_mul_left (PowerSeries.X * fk 1) hf3) (psMod_pow hf18 3)
    have hr : PowerSeries.X * fk 1 * fk 1 ^ 3 * (fk 2 ^ 9) ^ 3 = PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 27 := by ring
    rw [hr] at hm; exact hm
  have heq3 : psMod 3 (fk 1 ^ 28 * fk 2 ^ 3 + PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 27) (fk 1 ^ 12 * fk 2 ^ 11) := by
    have hR := psMod_add hR1 hR2
    rw [← hex] at hR
    exact psMod_trans (psMod_symm hR) hL
  have hsub : psMod 3 ((fk 1 ^ 24 - fk 1 ^ 8 * fk 2 ^ 8 + PowerSeries.X * fk 2 ^ 24) * (fk 1 ^ 4 * fk 2 ^ 3)) 0 := by
    have h0 := psMod_sub heq3 (psMod_refl 3 (fk 1 ^ 12 * fk 2 ^ 11))
    rw [sub_self] at h0
    have hr : (fk 1 ^ 24 - fk 1 ^ 8 * fk 2 ^ 8 + PowerSeries.X * fk 2 ^ 24) * (fk 1 ^ 4 * fk 2 ^ 3) =
        fk 1 ^ 28 * fk 2 ^ 3 + PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 27 - fk 1 ^ 12 * fk 2 ^ 11 := by ring
    rw [hr]; exact h0
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 4 * fk 2 ^ 3)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 4)
      (coeff_zero_pow_eq_one (fk_coeff_zero 2) 3))
  rw [zero_mul]; exact hsub

/-! Step 6: 2-dissection of `e1Series` and closing the main congruence -/



/-! Helper lemmas for extract3 2 and extract2 -/

lemma extract3_2_X_pow4_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 4 * substPow 3 p) = 0 := by
  rw [show PowerSeries.X ^ 4 * substPow 3 p =
    PowerSeries.X * substPow 3 (PowerSeries.X * p) by
      rw [substPow_mul (by omega), ← pow_one (PowerSeries.X : PowerSeries ℤ),
        substPow_X_pow (by omega)]; ring]
  exact extract3_2_X_mul_substPow3 _

lemma extract3_2_X_pow5_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 5 * substPow 3 p) = PowerSeries.X * p := by
  rw [show PowerSeries.X ^ 5 * substPow 3 p =
    PowerSeries.X ^ 2 * substPow 3 (PowerSeries.X * p) by
      rw [substPow_mul (by omega), ← pow_one (PowerSeries.X : PowerSeries ℤ),
        substPow_X_pow (by omega)]; ring]
  exact extract3_2_X_sq_mul_substPow3 _

lemma extract3_2_X_pow6_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 6 * substPow 3 p) = 0 := by
  rw [show PowerSeries.X ^ 6 * substPow 3 p =
    substPow 3 (PowerSeries.X ^ 2 * p) by
      rw [substPow_mul (by omega), substPow_X_pow (by omega)]]
  exact extract3_2_substPow3 _

lemma substPow_int_mul {k : ℕ} (hk : 0 < k) (c : ℤ) (p : PowerSeries ℤ) :
    substPow k ((c : PowerSeries ℤ) * p) = (c : PowerSeries ℤ) * substPow k p := by
  rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, substPow_mul hk, substPow_C hk]

lemma substPow_neg {k : ℕ} (hk : 0 < k) (p : PowerSeries ℤ) :
    substPow k (-p) = -substPow k p := by
  have h := substPow_int_mul hk (-1) p
  simpa using h

lemma psMod_neg {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) : psMod m (-p) (-q) := by
  simpa using psMod_mul_left (-1) h

lemma extract2_mul_0 (p q : PowerSeries ℤ) :
    extract2 0 (p * q) = extract2 0 p * extract2 0 q + PowerSeries.X * extract2 1 p * extract2 1 q := by
  ext d
  have hp := ps_eq_substPow2_extract2 p
  have hq := ps_eq_substPow2_extract2 q
  have hmul : p * q =
      substPow 2 (extract2 0 p * extract2 0 q + PowerSeries.X * extract2 1 p * extract2 1 q) +
      PowerSeries.X * substPow 2 (extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q) := by
    conv_lhs => rw [hp, hq]
    simp only [substPow_add, substPow_mul (by omega : 0 < 2), substPow_X (by omega : 0 < 2)]
    ring
  rw [hmul, extract2_add, extract2_0_substPow2, extract2_0_X_mul, extract2_1_substPow2, mul_zero, add_zero]

lemma extract2_mul_1 (p q : PowerSeries ℤ) :
    extract2 1 (p * q) = extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q := by
  ext d
  have hp := ps_eq_substPow2_extract2 p
  have hq := ps_eq_substPow2_extract2 q
  have hmul : p * q =
      substPow 2 (extract2 0 p * extract2 0 q + PowerSeries.X * extract2 1 p * extract2 1 q) +
      PowerSeries.X * substPow 2 (extract2 0 p * extract2 1 q + extract2 1 p * extract2 0 q) := by
    conv_lhs => rw [hp, hq]
    simp only [substPow_add, substPow_mul (by omega : 0 < 2), substPow_X (by omega : 0 < 2)]
    ring
  rw [hmul, extract2_add, extract2_1_substPow2, zero_add, extract2_1_X_mul, extract2_0_substPow2]

lemma extract2_sq_0 (p : PowerSeries ℤ) :
    extract2 0 (p ^ 2) = extract2 0 p ^ 2 + PowerSeries.X * extract2 1 p ^ 2 := by
  rw [sq, extract2_mul_0]; ring

lemma extract2_sq_1 (p : PowerSeries ℤ) :
    extract2 1 (p ^ 2) = 2 * extract2 0 p * extract2 1 p := by
  rw [sq, extract2_mul_1]; ring

/-! Step 1: Exact 3-dissection for r = 2 -/

lemma extract3_2_Akps3_exact :
    let J0 := extract3 0 jacobiCube
    let J02 := substPow 2 J0
    extract3 2 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9) =
      3 * (fk 3 ^ 3 * fk 6 ^ 3) *
        (J0 ^ 2 * J02 * fk 6 ^ 3 +
         3 * fk 3 ^ 6 * J02 ^ 2 +
         9 * PowerSeries.X * J0 * fk 3 ^ 3 * fk 6 ^ 6) := by
  intro J0 J02
  have h0 := Akps3_mul_substPow3_decomp
  dsimp only at h0
  have h := congr_arg (extract3 2) h0
  rw [extract3_mul_substPow3 (by omega), mul_assoc, extract3_substPow3_mul (by omega)] at h
  have hexp :
      let A := substPow 3 J0
      let B := 3 * PowerSeries.X * fk 9 ^ 3
      let A2 := substPow 3 J02
      let B2 := 3 * PowerSeries.X ^ 2 * fk 18 ^ 3
      (A ^ 2 + A * B + B ^ 2) * (A2 ^ 2 + A2 * B2 + B2 ^ 2) =
        substPow 3 (J0 ^ 2 * J02 ^ 2) +
        PowerSeries.C 3 * (PowerSeries.X * substPow 3 (J0 * fk 3 ^ 3 * J02 ^ 2)) +
        PowerSeries.C 9 * (PowerSeries.X ^ 2 * substPow 3 (fk 3 ^ 6 * J02 ^ 2)) +
        PowerSeries.C 3 * (PowerSeries.X ^ 2 * substPow 3 (J0 ^ 2 * J02 * fk 6 ^ 3)) +
        PowerSeries.C 9 * (PowerSeries.X ^ 3 * substPow 3 (J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3)) +
        PowerSeries.C 27 * (PowerSeries.X ^ 4 * substPow 3 (fk 3 ^ 6 * J02 * fk 6 ^ 3)) +
        PowerSeries.C 9 * (PowerSeries.X ^ 4 * substPow 3 (J0 ^ 2 * fk 6 ^ 6)) +
        PowerSeries.C 27 * (PowerSeries.X ^ 5 * substPow 3 (J0 * fk 3 ^ 3 * fk 6 ^ 6)) +
        PowerSeries.C 81 * (PowerSeries.X ^ 6 * substPow 3 (fk 3 ^ 6 * fk 6 ^ 6)) := by
    intro A B A2 B2
    have hfk9 : fk 9 ^ 3 = substPow 3 (fk 3 ^ 3) := by
      rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    have hfk18 : fk 18 ^ 3 = substPow 3 (fk 6 ^ 3) := by
      rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    dsimp only [A, B, A2, B2]
    rw [hfk9, hfk18]
    simp only [substPow_mul (by omega : 0 < 3), substPow_pow (by omega : 0 < 3), map_ofNat]
    ring
  dsimp only at hexp
  rw [hexp] at h
  simp only [extract3_add, extract3_C_mul, extract3_2_substPow3, extract3_2_X_mul_substPow3,
    extract3_2_X_sq_mul_substPow3, extract3_2_X_cube_mul_substPow3,
    extract3_2_X_pow4_mul_substPow3, extract3_2_X_pow5_mul_substPow3,
    extract3_2_X_pow6_mul_substPow3, mul_zero, add_zero, zero_add] at h
  simp only [map_ofNat] at h
  rw [h]; ring

noncomputable def e2Series : PowerSeries ℤ :=
  PowerSeries.mk fun d => (extract3 2 (Akps 3)).coeff d / 3

lemma three_dvd_extract3_2_Akps3 (d : ℕ) : (3 : ℤ) ∣ (extract3 2 (Akps 3)).coeff d := by
  have hmod : psMod 3 (extract3 2 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9)) 0 := by
    rw [extract3_2_Akps3_exact]
    intro n
    rw [map_zero, sub_zero, mul_assoc (3 : PowerSeries ℤ), C_three_mul, PowerSeries.coeff_C_mul]
    exact dvd_mul_right 3 _
  have h0 : psMod 3 (extract3 2 (Akps 3)) 0 := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 15 * fk 2 ^ 9)
      (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 15)
        (coeff_zero_pow_eq_one (fk_coeff_zero 2) 9))
    rw [zero_mul]; exact hmod
  have hd := h0 d; rw [map_zero, sub_zero] at hd; exact hd

lemma three_mul_e2Series : 3 * e2Series = extract3 2 (Akps 3) := by
  ext d
  rw [show (3 : PowerSeries ℤ) * e2Series = PowerSeries.C 3 * e2Series by simp,
    PowerSeries.coeff_C_mul]
  unfold e2Series; rw [PowerSeries.coeff_mk]
  obtain ⟨q, hq⟩ := three_dvd_extract3_2_Akps3 d
  omega

/-! Step 2: Reduction of e2Series mod 27 -/

lemma e2Series_mod27 :
    psMod 27 e2Series
      (fk 2 ^ 10 * psInv (fk 1) ^ 4 * borweinA ^ 8 * substPow 2 borweinA ^ 4 +
       3 * fk 1 ^ 12 * fk 2 ^ 2 * substPow 2 borweinA ^ 8 +
       9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) := by
  let a := borweinA
  let a2 := substPow 2 borweinA
  have hJ0 : extract3 0 jacobiCube = a * fk 1 := borweinA_mul_fk1.symm
  have hJ02 : substPow 2 (extract3 0 jacobiCube) = a2 * fk 2 := by
    rw [hJ0, substPow_mul (by omega), substPow_fk (by omega) (by omega)]
  have hex := extract3_2_Akps3_exact
  dsimp only at hex
  rw [← three_mul_e2Series, hJ02, hJ0] at hex
  have heq : e2Series * (fk 1 ^ 15 * fk 2 ^ 9) =
      (fk 3 ^ 3 * fk 6 ^ 3) *
        ((a * fk 1) ^ 2 * (a2 * fk 2) * fk 6 ^ 3 +
         3 * fk 3 ^ 6 * (a2 * fk 2) ^ 2 +
         9 * PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * fk 6 ^ 6) := by
    ext d
    have hd := congr_arg (PowerSeries.coeff d) hex
    rw [mul_assoc (3 : PowerSeries ℤ), C_three_mul, PowerSeries.coeff_C_mul,
      mul_assoc (3 : PowerSeries ℤ), C_three_mul, PowerSeries.coeff_C_mul] at hd
    omega
  have ha9 : psMod 27 (a ^ 9) 1 := borweinA_pow9_mod27
  have ha2_9 : psMod 27 (a2 ^ 9) 1 := by
    have h := psMod_substPow 2 ha9
    rw [substPow_pow (by omega), substPow_one (by omega)] at h; exact h
  have hf3 : psMod 27 (fk 3 ^ 3) (fk 1 ^ 9 * a ^ 6) := fk3_cube_mod27
  have hf6 : psMod 27 (fk 6 ^ 3) (fk 2 ^ 9 * a2 ^ 6) := fk6_cube_mod27
  have hT1 : psMod 27 ((fk 3 ^ 3 * fk 6 ^ 3) * ((a * fk 1) ^ 2 * (a2 * fk 2) * fk 6 ^ 3))
      (fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4) := by
    have h1 := psMod_mul (psMod_mul hf3 hf6) (psMod_mul_left ((a * fk 1) ^ 2 * (a2 * fk 2)) hf6)
    have hr : (fk 1 ^ 9 * a ^ 6 * (fk 2 ^ 9 * a2 ^ 6)) * ((a * fk 1) ^ 2 * (a2 * fk 2) * (fk 2 ^ 9 * a2 ^ 6)) =
        fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4 * a2 ^ 9 := by ring
    rw [hr] at h1
    exact psMod_trans h1 (by simpa [mul_one] using psMod_mul_left (fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4) ha2_9)
  have hT2 : psMod 27 ((fk 3 ^ 3 * fk 6 ^ 3) * (3 * fk 3 ^ 6 * (a2 * fk 2) ^ 2))
      (3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8) := by
    have hf3_9 : psMod 27 (fk 3 ^ 9) (fk 1 ^ 27 * a ^ 18) := by
      have h := psMod_pow hf3 3
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h; exact h
    have hre : (fk 3 ^ 3 * fk 6 ^ 3) * (3 * fk 3 ^ 6 * (a2 * fk 2) ^ 2) =
        3 * (fk 3 ^ 9 * fk 6 ^ 3) * (a2 * fk 2) ^ 2 := by ring
    rw [hre]
    have h1 := psMod_mul_right ((a2 * fk 2) ^ 2) (psMod_mul_left 3 (psMod_mul hf3_9 hf6))
    have hr : 3 * (fk 1 ^ 27 * a ^ 18 * (fk 2 ^ 9 * a2 ^ 6)) * (a2 * fk 2) ^ 2 =
        3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8 * (a ^ 9) ^ 2 := by ring
    rw [hr] at h1
    have ha18 : psMod 27 ((a ^ 9) ^ 2) 1 := by simpa [one_pow] using psMod_pow ha9 2
    exact psMod_trans h1 (by simpa [mul_one] using psMod_mul_left (3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8) ha18)
  have hT3 : psMod 27 ((fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * fk 6 ^ 6))
      (9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27) := by
    have hf3_3 : psMod 3 (fk 3 ^ 3) (fk 1 ^ 9) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 3
      rw [← pow_mul] at h; exact h
    have hf6_3 : psMod 3 (fk 6 ^ 3) (fk 2 ^ 9) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 2) (by omega))) 3
      rw [← pow_mul] at h; exact h
    have ha_3 : psMod 3 a 1 := by
      dsimp only [a]; rw [borweinA_eq_one_add_six_S]
      intro d
      have hx : (1 + 6 * borweinS) - 1 = PowerSeries.C 3 * (2 * borweinS) := by simp; ring
      rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _
    have hmod3 : psMod 3 (fk 3 ^ 3 * fk 6 ^ 3 * (PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * fk 6 ^ 6))
        (PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27) := by
      have hf6_6 : psMod 3 (fk 6 ^ 6) (fk 2 ^ 18) := by
        have h := psMod_pow hf6_3 2; rw [← pow_mul, ← pow_mul] at h; exact h
      have h1 := psMod_mul (psMod_mul hf3_3 hf6_3)
        (psMod_mul (psMod_mul (psMod_mul_left PowerSeries.X (psMod_mul_right (fk 1) ha_3)) hf3_3) hf6_6)
      have hr : fk 1 ^ 9 * fk 2 ^ 9 * (PowerSeries.X * (1 * fk 1) * fk 1 ^ 9 * fk 2 ^ 18) =
          PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27 := by ring
      rw [hr] at h1; exact h1
    have h9 := psMod_int_mul_left 9 hmod3
    have hL : (fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * fk 6 ^ 6) =
        ((9 : ℤ) : PowerSeries ℤ) * (fk 3 ^ 3 * fk 6 ^ 3 * (PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * fk 6 ^ 6)) := by
      simp; ring
    have hR : 9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27 =
        ((9 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27) := by simp; ring
    rw [hL, hR]
    simpa [show (9 : ℤ) * 3 = 27 by norm_num] using h9
  have hsum : psMod 27 (e2Series * (fk 1 ^ 15 * fk 2 ^ 9))
      (fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4 +
       3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8 +
       9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27) := by
    rw [heq, mul_add, mul_add]
    exact psMod_add (psMod_add hT1 hT2) hT3
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 15 * fk 2 ^ 9)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 15)
      (coeff_zero_pow_eq_one (fk_coeff_zero 2) 9))
  have hR : (fk 2 ^ 10 * psInv (fk 1) ^ 4 * a ^ 8 * a2 ^ 4 +
             3 * fk 1 ^ 12 * fk 2 ^ 2 * a2 ^ 8 +
             9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) * (fk 1 ^ 15 * fk 2 ^ 9) =
      fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4 +
      3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8 +
      9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27 := by
    have hinv : psInv (fk 1) ^ 4 * fk 1 ^ 15 = fk 1 ^ 11 := by
      calc psInv (fk 1) ^ 4 * fk 1 ^ 15 = (psInv (fk 1) * fk 1) ^ 4 * fk 1 ^ 11 := by ring
        _ = fk 1 ^ 11 := by rw [psInv_fk_mul 1]; ring
    calc (fk 2 ^ 10 * psInv (fk 1) ^ 4 * a ^ 8 * a2 ^ 4 +
          3 * fk 1 ^ 12 * fk 2 ^ 2 * a2 ^ 8 +
          9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) * (fk 1 ^ 15 * fk 2 ^ 9)
        = (psInv (fk 1) ^ 4 * fk 1 ^ 15) * fk 2 ^ 19 * a ^ 8 * a2 ^ 4 +
          3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8 +
          9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27 := by ring
      _ = fk 1 ^ 11 * fk 2 ^ 19 * a ^ 8 * a2 ^ 4 +
          3 * fk 1 ^ 27 * fk 2 ^ 11 * a2 ^ 8 +
          9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 27 := by rw [hinv]
  rw [hR]; exact hsum

/-! Step 3: 2-dissection of e2Series mod 27 -/

lemma W_mod3 : psMod 3 (psi * substPow 3 psi) (fk 2 ^ 8 * psInv (fk 1) ^ 4) := by
  have hW : psi * substPow 3 psi = fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) := by
    calc psi * substPow 3 psi
        = (psi * substPow 3 psi) * (fk 1 * psInv (fk 1)) * (fk 3 * psInv (fk 3)) := by
          rw [fk_mul_inv 1, fk_mul_inv 3]; ring
      _ = ((psi * substPow 3 psi) * (fk 1 * fk 3)) * psInv (fk 1) * psInv (fk 3) := by ring
      _ = fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) := by rw [W_mul_fk1_fk3]
  rw [hW]
  have hf6 : psMod 3 (fk 6 ^ 2) (fk 2 ^ 6) := by
    have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 2) (by omega))) 2
    rw [← pow_mul] at h; exact h
  have hf3 : psMod 3 (fk 3) (fk 1 ^ 3) := psMod_symm (psMod_fk_cube (k := 1) (by omega))
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 3 * fk 1 ^ 4)
    (coeff_zero_mul_eq_one (fk_coeff_zero 3) (coeff_zero_pow_eq_one (fk_coeff_zero 1) 4))
  have hL : fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) * (fk 3 * fk 1 ^ 4) =
      fk 1 ^ 3 * fk 2 ^ 2 * fk 6 ^ 2 := by
    calc fk 2 ^ 2 * fk 6 ^ 2 * psInv (fk 1) * psInv (fk 3) * (fk 3 * fk 1 ^ 4)
        = fk 1 ^ 3 * fk 2 ^ 2 * fk 6 ^ 2 * (psInv (fk 1) * fk 1) * (psInv (fk 3) * fk 3) := by ring
      _ = fk 1 ^ 3 * fk 2 ^ 2 * fk 6 ^ 2 := by rw [psInv_fk_mul 1, psInv_fk_mul 3]; ring
  have hR : fk 2 ^ 8 * psInv (fk 1) ^ 4 * (fk 3 * fk 1 ^ 4) = fk 2 ^ 8 * fk 3 := by
    calc fk 2 ^ 8 * psInv (fk 1) ^ 4 * (fk 3 * fk 1 ^ 4)
        = fk 2 ^ 8 * fk 3 * (psInv (fk 1) * fk 1) ^ 4 := by ring
      _ = fk 2 ^ 8 * fk 3 := by rw [psInv_fk_mul 1]; ring
  rw [hL, hR]
  have h1 := psMod_mul_left (fk 1 ^ 3 * fk 2 ^ 2) hf6
  have h2 := psMod_mul_left (fk 2 ^ 8) hf3
  have hr : fk 1 ^ 3 * fk 2 ^ 2 * fk 2 ^ 6 = fk 2 ^ 8 * fk 1 ^ 3 := by ring
  rw [hr] at h1
  exact psMod_trans h1 (psMod_symm h2)

lemma extract2_1_fk1_cube_div_fk3_mod9 :
    psMod 9 (extract2 1 (fk 1 ^ 3 * psInv (fk 3))) (-3 * (psi * substPow 3 psi)) := by
  let W := psi * substPow 3 psi
  have hA : fk 1 ^ 3 * psInv (fk 3) = substPow 3 borweinA - 3 * PowerSeries.X * fk 9 ^ 3 * psInv (fk 3) := by
    have hc := fk1_cube_dissect
    rw [← borweinA_mul_fk1, substPow_mul (by omega), substPow_fk (by omega) (by omega)] at hc
    rw [hc, sub_mul]
    have h1 : substPow 3 borweinA * fk 3 * psInv (fk 3) = substPow 3 borweinA := by
      rw [mul_assoc, fk_mul_inv 3, mul_one]
    rw [h1]
  have ha2 : borweinA = substPow 2 (substPow 2 borweinA) + PowerSeries.X * substPow 2 (6 * W) := by
    have h := ps_eq_substPow2_extract2 borweinA
    rw [extract2_0_borweinA, extract2_1_borweinA] at h
    simpa [W] using h
  have ha3 : substPow 3 borweinA = substPow 2 (substPow 6 borweinA) +
      PowerSeries.X * substPow 2 (PowerSeries.X * substPow 3 (6 * W)) := by
    have h := congr_arg (substPow 3) ha2
    rw [substPow_add, substPow_substPow (by omega) (by omega),
      substPow_substPow (by omega) (by omega),
      substPow_mul (by omega), substPow_X (by omega),
      substPow_substPow (by omega) (by omega)] at h
    have hL : substPow 2 (substPow 6 borweinA) = substPow 12 borweinA := by
      rw [substPow_substPow (by omega) (by omega)]
    have hR : PowerSeries.X * substPow 2 (PowerSeries.X * substPow 3 (6 * W)) =
        PowerSeries.X ^ 3 * substPow 6 (6 * W) := by
      rw [substPow_mul (by omega), substPow_X (by omega), substPow_substPow (by omega) (by omega)]
      ring
    rw [hL, hR]; exact h
  have hex_a3 : extract2 1 (substPow 3 borweinA) = 6 * PowerSeries.X * substPow 3 W := by
    rw [ha3, extract2_add, extract2_1_substPow2, zero_add, extract2_1_X_mul, extract2_0_substPow2,
      show (6 : PowerSeries ℤ) * W = ((6 : ℤ) : PowerSeries ℤ) * W by simp,
      substPow_int_mul (by omega)]
    simp; ring
  have hex_sub : extract2 1 (fk 1 ^ 3 * psInv (fk 3)) =
      6 * PowerSeries.X * substPow 3 W - 3 * extract2 0 (fk 9 ^ 3 * psInv (fk 3)) := by
    rw [hA, extract2_sub, hex_a3,
      show (3 : PowerSeries ℤ) * PowerSeries.X * fk 9 ^ 3 * psInv (fk 3) =
        PowerSeries.C 3 * (PowerSeries.X * (fk 9 ^ 3 * psInv (fk 3))) by simp; ring,
      extract2_C_mul, extract2_1_X_mul]
    simp
  have hf9_mod3 : psMod 3 (fk 9 ^ 3 * psInv (fk 3)) (substPow 3 (fk 1 ^ 8)) := by
    have hsub : fk 9 ^ 3 * psInv (fk 3) = substPow 3 (fk 3 ^ 3 * psInv (fk 1)) := by
      rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
        substPow_psInv_fk (by omega) (by omega)]
    rw [hsub]
    apply psMod_substPow 3
    have hf3_9 : psMod 3 (fk 3 ^ 3) (fk 1 ^ 9) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 3
      rw [← pow_mul] at h; exact h
    have hm := psMod_mul_right (psInv (fk 1)) hf3_9
    have hr : fk 1 ^ 9 * psInv (fk 1) = fk 1 ^ 8 := by
      calc fk 1 ^ 9 * psInv (fk 1) = fk 1 ^ 8 * (fk 1 * psInv (fk 1)) := by ring
        _ = fk 1 ^ 8 := by rw [fk_mul_inv 1, mul_one]
    rw [hr] at hm; exact hm
  have hex_f9 : psMod 3 (extract2 0 (fk 9 ^ 3 * psInv (fk 3))) (fk 1 ^ 12) := by
    have h1 := extract2_psMod (r := 0) hf9_mod3
    have hcomm : extract2 0 (substPow 3 (fk 1 ^ 8)) = substPow 3 (extract2 0 (fk 1 ^ 8)) := by
      ext d
      rw [extract2_coeff, add_zero, substPow_coeff, substPow_coeff]
      by_cases h3 : 3 ∣ d
      · have h32 : 3 ∣ 2 * d := dvd_mul_of_dvd_right h3 2
        rw [ite_eq_left h32, ite_eq_left h3, extract2_coeff, add_zero]
        obtain ⟨k, rfl⟩ := h3
        have hk : 2 * (3 * k) / 3 = 2 * (3 * k / 3) := by omega
        rw [hk]
      · have h32 : ¬ (3 ∣ 2 * d) := by omega
        rw [ite_eq_right h32, ite_eq_right h3]
    rw [hcomm] at h1
    have h8 : psMod 3 (extract2 0 (fk 1 ^ 8)) (fk 1 ^ 4) := by
      rw [← extract2_0_fk1_pow8_eq]; exact E4_sq_add_X_O4_sq_mod3
    have h2 := psMod_substPow 3 h8
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)] at h2
    have h3 : psMod 3 (fk 3 ^ 4) (fk 1 ^ 12) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 4
      rw [← pow_mul] at h; exact h
    exact psMod_trans (psMod_trans h1 h2) h3
  have hW3 : psMod 3 (substPow 3 W) (fk 2 ^ 24 * psInv (fk 1) ^ 12) := by
    have h1 : psMod 3 (substPow 3 W) (fk 6 ^ 8 * psInv (fk 3) ^ 4) := by
      have h := psMod_substPow 3 W_mod3
      have hR : substPow 3 (fk 2 ^ 8 * psInv (fk 1) ^ 4) = fk 6 ^ 8 * psInv (fk 3) ^ 4 := by
        rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
          substPow_pow (by omega), substPow_psInv_fk (by omega) (by omega)]
      rw [hR] at h; exact h
    have hf6 : psMod 3 (fk 6 ^ 8) (fk 2 ^ 24) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 2) (by omega))) 8
      rw [← pow_mul] at h; exact h
    have hf3 : psMod 3 (fk 3 ^ 4) (fk 1 ^ 12) := by
      have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 4
      rw [← pow_mul] at h; exact h
    apply psMod_trans h1
    apply psMod_cancel_of_coeff_zero_eq_one (u := fk 3 ^ 4 * fk 1 ^ 12)
      (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 3) 4)
        (coeff_zero_pow_eq_one (fk_coeff_zero 1) 12))
    have hL : fk 6 ^ 8 * psInv (fk 3) ^ 4 * (fk 3 ^ 4 * fk 1 ^ 12) = fk 6 ^ 8 * fk 1 ^ 12 := by
      calc fk 6 ^ 8 * psInv (fk 3) ^ 4 * (fk 3 ^ 4 * fk 1 ^ 12)
          = fk 6 ^ 8 * fk 1 ^ 12 * (psInv (fk 3) * fk 3) ^ 4 := by ring
        _ = fk 6 ^ 8 * fk 1 ^ 12 := by rw [psInv_fk_mul 3]; ring
    have hR : fk 2 ^ 24 * psInv (fk 1) ^ 12 * (fk 3 ^ 4 * fk 1 ^ 12) = fk 2 ^ 24 * fk 3 ^ 4 := by
      calc fk 2 ^ 24 * psInv (fk 1) ^ 12 * (fk 3 ^ 4 * fk 1 ^ 12)
          = fk 2 ^ 24 * fk 3 ^ 4 * (psInv (fk 1) * fk 1) ^ 12 := by ring
        _ = fk 2 ^ 24 * fk 3 ^ 4 := by rw [psInv_fk_mul 1]; ring
    rw [hL, hR]
    exact psMod_trans (psMod_mul_right (fk 1 ^ 12) hf6) (psMod_symm (psMod_mul_left (fk 2 ^ 24) hf3))
  have hmod3 : psMod 3 (2 * PowerSeries.X * substPow 3 W - extract2 0 (fk 9 ^ 3 * psInv (fk 3))) (-W) := by
    have h1 := psMod_sub (psMod_mul_left (2 * PowerSeries.X) hW3) hex_f9
    have h2 : psMod 3 (2 * PowerSeries.X * (fk 2 ^ 24 * psInv (fk 1) ^ 12) - fk 1 ^ 12)
        (-(fk 2 ^ 8 * psInv (fk 1) ^ 4)) := by
      have hfin := psMod_mul_left (-psInv (fk 1) ^ 12) final_mod3_identity
      rw [mul_zero] at hfin
      have h3 : psMod 3 (2 * PowerSeries.X * (fk 2 ^ 24 * psInv (fk 1) ^ 12) - fk 1 ^ 12 -
          (-(fk 2 ^ 8 * psInv (fk 1) ^ 4))) 0 := by
        have hre : 2 * PowerSeries.X * (fk 2 ^ 24 * psInv (fk 1) ^ 12) - fk 1 ^ 12 -
            (-(fk 2 ^ 8 * psInv (fk 1) ^ 4)) =
            -psInv (fk 1) ^ 12 * (fk 1 ^ 24 - fk 1 ^ 8 * fk 2 ^ 8 + PowerSeries.X * fk 2 ^ 24) +
            PowerSeries.C 3 * (PowerSeries.X * fk 2 ^ 24 * psInv (fk 1) ^ 12) := by
          have hi1 : psInv (fk 1) ^ 12 * fk 1 ^ 24 = fk 1 ^ 12 := by
            calc psInv (fk 1) ^ 12 * fk 1 ^ 24 = (psInv (fk 1) * fk 1) ^ 12 * fk 1 ^ 12 := by ring
              _ = fk 1 ^ 12 := by rw [psInv_fk_mul 1]; ring
          have hi2 : psInv (fk 1) ^ 12 * fk 1 ^ 8 = psInv (fk 1) ^ 4 := by
            calc psInv (fk 1) ^ 12 * fk 1 ^ 8 = psInv (fk 1) ^ 4 * (psInv (fk 1) * fk 1) ^ 8 := by ring
              _ = psInv (fk 1) ^ 4 := by rw [psInv_fk_mul 1]; ring
          calc 2 * PowerSeries.X * (fk 2 ^ 24 * psInv (fk 1) ^ 12) - fk 1 ^ 12 -
                (-(fk 2 ^ 8 * psInv (fk 1) ^ 4))
              = 2 * PowerSeries.X * fk 2 ^ 24 * psInv (fk 1) ^ 12 -
                (psInv (fk 1) ^ 12 * fk 1 ^ 24) + fk 2 ^ 8 * (psInv (fk 1) ^ 12 * fk 1 ^ 8) := by
                  rw [hi1, hi2]; ring
            _ = -psInv (fk 1) ^ 12 * (fk 1 ^ 24 - fk 1 ^ 8 * fk 2 ^ 8 + PowerSeries.X * fk 2 ^ 24) +
                PowerSeries.C 3 * (PowerSeries.X * fk 2 ^ 24 * psInv (fk 1) ^ 12) := by simp; ring
        rw [hre]
        have hC3 : psMod 3 (PowerSeries.C 3 * (PowerSeries.X * fk 2 ^ 24 * psInv (fk 1) ^ 12)) 0 := by
          intro d; rw [map_zero, sub_zero, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _
        simpa [add_zero] using psMod_add hfin hC3
      intro d
      have hd := h3 d; rw [map_zero, sub_zero, map_sub] at hd; exact hd
    exact psMod_trans (psMod_trans h1 h2) (psMod_neg (psMod_symm W_mod3))
  rw [hex_sub]
  have h9 := psMod_int_mul_left 3 hmod3
  have hL : 6 * PowerSeries.X * substPow 3 W - 3 * extract2 0 (fk 9 ^ 3 * psInv (fk 3)) =
      ((3 : ℤ) : PowerSeries ℤ) * (2 * PowerSeries.X * substPow 3 W - extract2 0 (fk 9 ^ 3 * psInv (fk 3))) := by
    simp; ring
  have hR : -3 * W = ((3 : ℤ) : PowerSeries ℤ) * (-W) := by simp
  rw [hL, hR]
  simpa [show (3 : ℤ) * 3 = 9 by norm_num] using h9

lemma E0_sq_add_X_E1_sq_mod3 :
    psMod 3 (extract2 0 (psInv (fk 1) ^ 4) ^ 2 + PowerSeries.X * extract2 1 (psInv (fk 1) ^ 4) ^ 2)
      (fk 2 ^ 8 * psInv (fk 1) ^ 20) := by
  let E0 := extract2 0 (psInv (fk 1) ^ 4)
  let E1 := extract2 1 (psInv (fk 1) ^ 4)
  change psMod 3 (E0 ^ 2 + PowerSeries.X * E1 ^ 2) (fk 2 ^ 8 * psInv (fk 1) ^ 20)
  have hE0 : E0 = fk 2 ^ 4 * psInv (fk 1) ^ 12 * extract2 0 (fk 1 ^ 4) := by
    dsimp only [E0]; rw [extract2_0_psInv_fk1_pow4, extract2_0_fk1_pow4_eq]; ring
  have hE1 : E1 = -(fk 2 ^ 4 * psInv (fk 1) ^ 12) * extract2 1 (fk 1 ^ 4) := by
    dsimp only [E1]; rw [extract2_1_psInv_fk1_pow4, extract2_1_fk1_pow4_eq]
    have h1i : psInv (fk 1) ^ 12 * fk 1 ^ 2 = psInv (fk 1) ^ 10 := by
      calc psInv (fk 1) ^ 12 * fk 1 ^ 2 = psInv (fk 1) ^ 10 * (psInv (fk 1) * fk 1) ^ 2 := by ring
        _ = psInv (fk 1) ^ 10 := by rw [psInv_fk_mul 1]; ring
    have h2i : fk 2 ^ 4 * psInv (fk 2) ^ 2 = fk 2 ^ 2 := by
      calc fk 2 ^ 4 * psInv (fk 2) ^ 2 = fk 2 ^ 2 * (fk 2 * psInv (fk 2)) ^ 2 := by ring
        _ = fk 2 ^ 2 := by rw [fk_mul_inv 2]; ring
    calc 4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10
        = 4 * (fk 2 ^ 4 * psInv (fk 2) ^ 2) * fk 4 ^ 4 * (psInv (fk 1) ^ 12 * fk 1 ^ 2) := by
          rw [h1i, h2i]
      _ = -(fk 2 ^ 4 * psInv (fk 1) ^ 12) * (-4 * fk 1 ^ 2 * fk 4 ^ 4 * psInv (fk 2) ^ 2) := by ring
  have hre : E0 ^ 2 + PowerSeries.X * E1 ^ 2 =
      fk 2 ^ 8 * psInv (fk 1) ^ 24 *
        (extract2 0 (fk 1 ^ 4) ^ 2 + PowerSeries.X * extract2 1 (fk 1 ^ 4) ^ 2) := by
    rw [hE0, hE1]; ring
  rw [hre]
  have hm := psMod_mul_left (fk 2 ^ 8 * psInv (fk 1) ^ 24) E4_sq_add_X_O4_sq_mod3
  have hr : fk 2 ^ 8 * psInv (fk 1) ^ 24 * fk 1 ^ 4 = fk 2 ^ 8 * psInv (fk 1) ^ 20 := by
    calc fk 2 ^ 8 * psInv (fk 1) ^ 24 * fk 1 ^ 4
        = fk 2 ^ 8 * psInv (fk 1) ^ 20 * (psInv (fk 1) * fk 1) ^ 4 := by ring
      _ = fk 2 ^ 8 * psInv (fk 1) ^ 20 := by rw [psInv_fk_mul 1]; ring
  rw [hr] at hm; exact hm

lemma extract2_0_W_sq_mod3 :
    psMod 3 (extract2 0 ((psi * substPow 3 psi) ^ 2)) (fk 2 ^ 8 * psInv (fk 1) ^ 4) := by
  have h1 := extract2_psMod (r := 0) (psMod_pow W_mod3 2)
  have hre : (fk 2 ^ 8 * psInv (fk 1) ^ 4) ^ 2 = substPow 2 (fk 1 ^ 16) * psInv (fk 1) ^ 8 := by
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]; ring
  have h8 : extract2 0 (psInv (fk 1) ^ 8) =
      extract2 0 (psInv (fk 1) ^ 4) ^ 2 + PowerSeries.X * extract2 1 (psInv (fk 1) ^ 4) ^ 2 := by
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_0]
  rw [hre, extract2_substPow2_mul (by omega), h8] at h1
  have h2 := psMod_mul_left (fk 1 ^ 16) E0_sq_add_X_E1_sq_mod3
  have hr : fk 1 ^ 16 * (fk 2 ^ 8 * psInv (fk 1) ^ 20) = fk 2 ^ 8 * psInv (fk 1) ^ 4 := by
    calc fk 1 ^ 16 * (fk 2 ^ 8 * psInv (fk 1) ^ 20)
        = fk 2 ^ 8 * psInv (fk 1) ^ 4 * (fk 1 * psInv (fk 1)) ^ 16 := by ring
      _ = fk 2 ^ 8 * psInv (fk 1) ^ 4 := by rw [fk_mul_inv 1]; ring
  rw [hr] at h2
  exact psMod_trans h1 h2


-- Helpers for extract3 (r = 0, 1) and Akps 6 = Akps 3 ^ 2

lemma substPow_coeff_not_dvd {k d : ℕ} (hd : ¬ k ∣ d) (p : PowerSeries ℤ) :
    (substPow k p).coeff d = 0 := by
  rw [substPow_coeff]; simp [hd]

lemma coeff_X_mul_eq (p : PowerSeries ℤ) (d : ℕ) :
    (PowerSeries.X * p).coeff d = if 1 ≤ d then p.coeff (d - 1) else 0 := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul']

lemma ps_eq_substPow3_extract3 (p : PowerSeries ℤ) :
    p = substPow 3 (extract3 0 p) +
        PowerSeries.X * substPow 3 (extract3 1 p) +
        PowerSeries.X ^ 2 * substPow 3 (extract3 2 p) := by
  ext d
  rw [map_add, map_add, coeff_X_mul_eq, PowerSeries.coeff_X_pow_mul']
  have hmod := Nat.div_add_mod d 3
  have hlt : d % 3 < 3 := Nat.mod_lt d (by omega)
  rcases (show d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 by omega) with h0 | h1 | h2
  · have hd : d = 3 * (d / 3) := by omega
    rw [hd, substPow_coeff_mul (by omega), extract3_coeff]
    have h1' : (if 1 ≤ 3 * (d / 3) then (substPow 3 (extract3 1 p)).coeff (3 * (d / 3) - 1) else 0) = 0 := by
      split_ifs with hle
      · exact substPow_coeff_not_dvd (by omega) _
      · rfl
    have h2' : (if 2 ≤ 3 * (d / 3) then (substPow 3 (extract3 2 p)).coeff (3 * (d / 3) - 2) else 0) = 0 := by
      split_ifs with hle
      · exact substPow_coeff_not_dvd (by omega) _
      · rfl
    rw [h1', h2']; simp
  · have hd : d = 3 * (d / 3) + 1 := by omega
    rw [hd, substPow_coeff_not_dvd (by omega)]
    have h1' : (if 1 ≤ 3 * (d / 3) + 1 then (substPow 3 (extract3 1 p)).coeff (3 * (d / 3) + 1 - 1) else 0) =
        p.coeff (3 * (d / 3) + 1) := by
      split_ifs with hle
      · rw [show 3 * (d / 3) + 1 - 1 = 3 * (d / 3) by omega, substPow_coeff_mul (by omega), extract3_coeff]
      · omega
    have h2' : (if 2 ≤ 3 * (d / 3) + 1 then (substPow 3 (extract3 2 p)).coeff (3 * (d / 3) + 1 - 2) else 0) = 0 := by
      split_ifs with hle
      · exact substPow_coeff_not_dvd (by omega) _
      · rfl
    rw [h1', h2']; simp
  · have hd : d = 3 * (d / 3) + 2 := by omega
    rw [hd, substPow_coeff_not_dvd (by omega)]
    have h1' : (if 1 ≤ 3 * (d / 3) + 2 then (substPow 3 (extract3 1 p)).coeff (3 * (d / 3) + 2 - 1) else 0) = 0 := by
      split_ifs with hle
      · exact substPow_coeff_not_dvd (by omega) _
      · rfl
    have h2' : (if 2 ≤ 3 * (d / 3) + 2 then (substPow 3 (extract3 2 p)).coeff (3 * (d / 3) + 2 - 2) else 0) =
        p.coeff (3 * (d / 3) + 2) := by
      split_ifs with hle
      · rw [show 3 * (d / 3) + 2 - 2 = 3 * (d / 3) by omega, substPow_coeff_mul (by omega), extract3_coeff]
      · omega
    rw [h1', h2']; simp

lemma extract3_0_X_pow_mul_substPow3 {k : ℕ} (p : PowerSeries ℤ) :
    extract3 0 (PowerSeries.X ^ (3 * k) * substPow 3 p) = PowerSeries.X ^ k * p := by
  have h : PowerSeries.X ^ (3 * k) * substPow 3 p = substPow 3 (PowerSeries.X ^ k * p) := by
    rw [substPow_mul (by omega), substPow_X_pow (by omega)]
  rw [h, extract3_0_substPow3]

lemma extract3_0_X_pow_not_dvd_substPow3 {r : ℕ} (hr : ¬ 3 ∣ r) (p : PowerSeries ℤ) :
    extract3 0 (PowerSeries.X ^ r * substPow 3 p) = 0 := by
  ext d
  rw [extract3_coeff, map_zero, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact substPow_coeff_not_dvd (by omega) _
  · rfl

lemma extract3_1_substPow3 (p : PowerSeries ℤ) :
    extract3 1 (substPow 3 p) = 0 := by
  ext d; rw [extract3_coeff, map_zero]
  exact substPow_coeff_not_dvd (by omega) _

lemma extract3_1_X_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 1 (PowerSeries.X * substPow 3 p) = p := by
  ext d; rw [extract3_coeff, coeff_X_mul_eq]
  split_ifs with hle
  · rw [show 3 * d + 1 - 1 = 3 * d by omega, substPow_coeff_mul (by omega)]
  · omega

lemma extract3_1_X_pow_mul_substPow3 (r : ℕ) (p : PowerSeries ℤ) :
    extract3 1 (PowerSeries.X ^ (3 * r + 1) * substPow 3 p) = PowerSeries.X ^ r * p := by
  have h : PowerSeries.X ^ (3 * r + 1) * substPow 3 p =
      PowerSeries.X * substPow 3 (PowerSeries.X ^ r * p) := by
    rw [substPow_mul (by omega), substPow_X_pow (by omega)]; ring
  rw [h, extract3_1_X_mul_substPow3]

lemma extract3_1_X_pow_not_mod1_substPow3 {r : ℕ} (hr : r % 3 ≠ 1) (p : PowerSeries ℤ) :
    extract3 1 (PowerSeries.X ^ r * substPow 3 p) = 0 := by
  ext d
  rw [extract3_coeff, map_zero, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact substPow_coeff_not_dvd (by omega) _
  · rfl

lemma Akps6_eq_Akps3_sq : Akps 6 = Akps 3 ^ 2 := by
  rw [Akps_eq_pow 6, Akps_eq_pow 3]; ring

lemma extract3_1_Akps6 :
    extract3 1 (Akps 6) =
      2 * extract3 0 (Akps 3) * extract3 1 (Akps 3) +
      PowerSeries.X * extract3 2 (Akps 3) ^ 2 := by
  let f0 := extract3 0 (Akps 3)
  let f1 := extract3 1 (Akps 3)
  let f2 := extract3 2 (Akps 3)
  have h3 : Akps 3 = substPow 3 f0 + PowerSeries.X * substPow 3 f1 + PowerSeries.X ^ 2 * substPow 3 f2 :=
    ps_eq_substPow3_extract3 (Akps 3)
  have hsq : Akps 6 =
      substPow 3 (f0 ^ 2) +
      PowerSeries.X ^ 3 * substPow 3 (2 * f1 * f2) +
      PowerSeries.X * substPow 3 (2 * f0 * f1) +
      PowerSeries.X ^ 4 * substPow 3 (f2 ^ 2) +
      PowerSeries.X ^ 2 * substPow 3 (f1 ^ 2 + 2 * f0 * f2) := by
    rw [Akps6_eq_Akps3_sq, h3]
    have hs2 : substPow 3 (2 : PowerSeries ℤ) = 2 := by
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by simp, substPow_C (by omega)]
    simp only [substPow_add, substPow_mul (by omega : 0 < 3), substPow_pow (by omega : 0 < 3), hs2]
    ring
  rw [hsq, extract3_add, extract3_add, extract3_add, extract3_add,
    extract3_1_substPow3,
    extract3_1_X_pow_not_mod1_substPow3 (r := 3) (by omega),
    extract3_1_X_mul_substPow3,
    show PowerSeries.X ^ 4 * substPow 3 (f2 ^ 2) =
      PowerSeries.X ^ (3 * 1 + 1) * substPow 3 (f2 ^ 2) by ring,
    extract3_1_X_pow_mul_substPow3 1,
    extract3_1_X_pow_not_mod1_substPow3 (r := 2) (by omega)]
  simp only [zero_add, add_zero, pow_one]; rfl

-- Exact formulas for extract3 0 (Akps 3) and extract3 1 (Akps 3)

lemma extract3_0_Akps3_exact :
    let J0 := extract3 0 jacobiCube
    let J02 := substPow 2 J0
    extract3 0 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9) =
      (fk 3 ^ 3 * fk 6 ^ 3) *
        (J0 ^ 2 * J02 ^ 2 +
         9 * PowerSeries.X * J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3 +
         81 * PowerSeries.X ^ 2 * fk 3 ^ 6 * fk 6 ^ 6) := by
  intro J0 J02
  have h := congr_arg (extract3 0) Akps3_mul_substPow3_decomp
  rw [extract3_mul_substPow3 (by omega), mul_assoc, extract3_substPow3_mul (by omega)] at h
  have hB : (3 : PowerSeries ℤ) * PowerSeries.X * fk 9 ^ 3 = PowerSeries.X * substPow 3 (3 * fk 3 ^ 3) := by
    rw [show (3 : PowerSeries ℤ) * fk 3 ^ 3 = ((3 : ℤ) : PowerSeries ℤ) * fk 3 ^ 3 by simp,
      substPow_int_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    simp; ring
  have hB2 : (3 : PowerSeries ℤ) * PowerSeries.X ^ 2 * fk 18 ^ 3 =
      PowerSeries.X ^ 2 * substPow 3 (3 * fk 6 ^ 3) := by
    rw [show (3 : PowerSeries ℤ) * fk 6 ^ 3 = ((3 : ℤ) : PowerSeries ℤ) * fk 6 ^ 3 by simp,
      substPow_int_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    simp; ring
  have hexp : (substPow 3 J0 ^ 2 + substPow 3 J0 * (3 * PowerSeries.X * fk 9 ^ 3) +
        (3 * PowerSeries.X * fk 9 ^ 3) ^ 2) *
      (substPow 3 J02 ^ 2 + substPow 3 J02 * (3 * PowerSeries.X ^ 2 * fk 18 ^ 3) +
        (3 * PowerSeries.X ^ 2 * fk 18 ^ 3) ^ 2) =
      substPow 3 (J0 ^ 2 * J02 ^ 2) +
      PowerSeries.X ^ 1 * substPow 3 (3 * J0 * fk 3 ^ 3 * J02 ^ 2) +
      PowerSeries.X ^ 2 * substPow 3 (3 * J0 ^ 2 * J02 * fk 6 ^ 3 + 9 * fk 3 ^ 6 * J02 ^ 2) +
      PowerSeries.X ^ 3 * substPow 3 (9 * J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3) +
      PowerSeries.X ^ 4 * substPow 3 (9 * J0 ^ 2 * fk 6 ^ 6 + 27 * fk 3 ^ 6 * J02 * fk 6 ^ 3) +
      PowerSeries.X ^ 5 * substPow 3 (27 * J0 * fk 3 ^ 3 * fk 6 ^ 6) +
      PowerSeries.X ^ 6 * substPow 3 (81 * fk 3 ^ 6 * fk 6 ^ 6) := by
    rw [hB, hB2]
    simp only [substPow_add, substPow_mul (by omega : 0 < 3), substPow_pow (by omega : 0 < 3),
      show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp,
      show (9 : PowerSeries ℤ) = PowerSeries.C 9 by simp,
      show (27 : PowerSeries ℤ) = PowerSeries.C 27 by simp,
      show (81 : PowerSeries ℤ) = PowerSeries.C 81 by simp,
      substPow_C (by omega : 0 < 3)]
    simp; ring
  rw [hexp] at h
  simp only [extract3_add] at h
  rw [extract3_0_substPow3,
    extract3_0_X_pow_not_dvd_substPow3 (r := 1) (by omega),
    extract3_0_X_pow_not_dvd_substPow3 (r := 2) (by omega),
    show PowerSeries.X ^ 3 * substPow 3 (9 * J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3) =
      PowerSeries.X ^ (3 * 1) * substPow 3 (9 * J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3) by ring,
    extract3_0_X_pow_mul_substPow3 (k := 1),
    extract3_0_X_pow_not_dvd_substPow3 (r := 4) (by omega),
    extract3_0_X_pow_not_dvd_substPow3 (r := 5) (by omega),
    show PowerSeries.X ^ 6 * substPow 3 (81 * fk 3 ^ 6 * fk 6 ^ 6) =
      PowerSeries.X ^ (3 * 2) * substPow 3 (81 * fk 3 ^ 6 * fk 6 ^ 6) by ring,
    extract3_0_X_pow_mul_substPow3 (k := 2)] at h
  rw [h]; ring

lemma extract3_1_Akps3_exact :
    let J0 := extract3 0 jacobiCube
    let J02 := substPow 2 J0
    extract3 1 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9) =
      3 * ((fk 3 ^ 3 * fk 6 ^ 3) *
        (J0 * fk 3 ^ 3 * J02 ^ 2 +
         3 * PowerSeries.X * J0 ^ 2 * fk 6 ^ 6 +
         9 * PowerSeries.X * fk 3 ^ 6 * J02 * fk 6 ^ 3)) := by
  intro J0 J02
  have h := congr_arg (extract3 1) Akps3_mul_substPow3_decomp
  rw [extract3_mul_substPow3 (by omega), mul_assoc, extract3_substPow3_mul (by omega)] at h
  have hB : (3 : PowerSeries ℤ) * PowerSeries.X * fk 9 ^ 3 = PowerSeries.X * substPow 3 (3 * fk 3 ^ 3) := by
    rw [show (3 : PowerSeries ℤ) * fk 3 ^ 3 = ((3 : ℤ) : PowerSeries ℤ) * fk 3 ^ 3 by simp,
      substPow_int_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    simp; ring
  have hB2 : (3 : PowerSeries ℤ) * PowerSeries.X ^ 2 * fk 18 ^ 3 =
      PowerSeries.X ^ 2 * substPow 3 (3 * fk 6 ^ 3) := by
    rw [show (3 : PowerSeries ℤ) * fk 6 ^ 3 = ((3 : ℤ) : PowerSeries ℤ) * fk 6 ^ 3 by simp,
      substPow_int_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    simp; ring
  have hexp : (substPow 3 J0 ^ 2 + substPow 3 J0 * (3 * PowerSeries.X * fk 9 ^ 3) +
        (3 * PowerSeries.X * fk 9 ^ 3) ^ 2) *
      (substPow 3 J02 ^ 2 + substPow 3 J02 * (3 * PowerSeries.X ^ 2 * fk 18 ^ 3) +
        (3 * PowerSeries.X ^ 2 * fk 18 ^ 3) ^ 2) =
      substPow 3 (J0 ^ 2 * J02 ^ 2) +
      PowerSeries.X ^ 1 * substPow 3 (3 * J0 * fk 3 ^ 3 * J02 ^ 2) +
      PowerSeries.X ^ 2 * substPow 3 (3 * J0 ^ 2 * J02 * fk 6 ^ 3 + 9 * fk 3 ^ 6 * J02 ^ 2) +
      PowerSeries.X ^ 3 * substPow 3 (9 * J0 * fk 3 ^ 3 * J02 * fk 6 ^ 3) +
      PowerSeries.X ^ 4 * substPow 3 (9 * J0 ^ 2 * fk 6 ^ 6 + 27 * fk 3 ^ 6 * J02 * fk 6 ^ 3) +
      PowerSeries.X ^ 5 * substPow 3 (27 * J0 * fk 3 ^ 3 * fk 6 ^ 6) +
      PowerSeries.X ^ 6 * substPow 3 (81 * fk 3 ^ 6 * fk 6 ^ 6) := by
    rw [hB, hB2]
    simp only [substPow_add, substPow_mul (by omega : 0 < 3), substPow_pow (by omega : 0 < 3),
      show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp,
      show (9 : PowerSeries ℤ) = PowerSeries.C 9 by simp,
      show (27 : PowerSeries ℤ) = PowerSeries.C 27 by simp,
      show (81 : PowerSeries ℤ) = PowerSeries.C 81 by simp,
      substPow_C (by omega : 0 < 3)]
    simp; ring
  rw [hexp] at h
  simp only [extract3_add] at h
  rw [extract3_1_substPow3,
    show PowerSeries.X ^ 1 * substPow 3 (3 * J0 * fk 3 ^ 3 * J02 ^ 2) =
      PowerSeries.X * substPow 3 (3 * J0 * fk 3 ^ 3 * J02 ^ 2) by ring,
    extract3_1_X_mul_substPow3,
    extract3_1_X_pow_not_mod1_substPow3 (r := 2) (by omega),
    extract3_1_X_pow_not_mod1_substPow3 (r := 3) (by omega),
    show PowerSeries.X ^ 4 * substPow 3 (9 * J0 ^ 2 * fk 6 ^ 6 + 27 * fk 3 ^ 6 * J02 * fk 6 ^ 3) =
      PowerSeries.X ^ (3 * 1 + 1) * substPow 3 (9 * J0 ^ 2 * fk 6 ^ 6 + 27 * fk 3 ^ 6 * J02 * fk 6 ^ 3) by ring,
    extract3_1_X_pow_mul_substPow3 1,
    extract3_1_X_pow_not_mod1_substPow3 (r := 5) (by omega),
    extract3_1_X_pow_not_mod1_substPow3 (r := 6) (by omega)] at h
  rw [h]; ring

noncomputable def e1Series560D : PowerSeries ℤ :=
  PowerSeries.mk fun d => (extract3 1 (Akps 3)).coeff d / 3

lemma three_dvd_extract3_1_Akps3 (d : ℕ) : (3 : ℤ) ∣ (extract3 1 (Akps 3)).coeff d := by
  have h : psMod 3 (extract3 1 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9)) 0 := by
    rw [extract3_1_Akps3_exact]
    intro m; rw [map_zero, sub_zero, C_three_mul, PowerSeries.coeff_C_mul]
    exact dvd_mul_right 3 _
  have h0 : psMod 3 (extract3 1 (Akps 3)) 0 := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 15 * fk 2 ^ 9)
      (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 15)
        (coeff_zero_pow_eq_one (fk_coeff_zero 2) 9))
    simpa using h
  have hd := h0 d; rw [map_zero, sub_zero] at hd; exact hd

lemma three_mul_e1Series560D : 3 * e1Series560D = extract3 1 (Akps 3) := by
  ext d
  rw [C_three_mul, PowerSeries.coeff_C_mul]
  unfold e1Series560D
  rw [PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (three_dvd_extract3_1_Akps3 d)

noncomputable def H560D : PowerSeries ℤ :=
  2 * extract3 0 (Akps 3) * e1Series560D + 3 * PowerSeries.X * e2Series ^ 2

lemma three_mul_H560D : 3 * H560D = extract3 1 (Akps 6) := by
  unfold H560D
  rw [extract3_1_Akps6, ← three_mul_e1Series560D, ← three_mul_e2Series]
  ring

-- Mod 81 formulas for fk 3 ^ 3, fk 6 ^ 3, f0, e1, H560D

lemma borweinA_coeff_zero : borweinA.coeff 0 = 1 := by
  have h := congr_arg (PowerSeries.coeff 0) borweinA_mul_fk1
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    fk_coeff_zero 1, mul_one, extract3_coeff, show 3 * 0 + 0 = 0 by omega,
    ← fk1_cube_eq_jacobiCube, coeff_zero_pow_eq_one (fk_coeff_zero 1) 3] at h
  exact h

lemma fk3_cube_mod81 :
    psMod 81 (fk 3 ^ 3)
      (fk 1 ^ 9 * psInv borweinA ^ 3 * (1 + 27 * PowerSeries.X * fk 1 ^ 24)) := by
  let a := borweinA
  have hsub := fk3_cube_mul_J0_cube_sub
  rw [← borweinA_mul_fk1] at hsub
  have heq : fk 3 ^ 3 * (a ^ 3 * fk 1 ^ 3) = fk 1 ^ 12 + 27 * PowerSeries.X * fk 3 ^ 12 := by
    have h1 : fk 3 ^ 3 * (a ^ 3 * fk 1 ^ 3) - 27 * PowerSeries.X * fk 3 ^ 12 = fk 1 ^ 12 := by
      calc fk 3 ^ 3 * (a ^ 3 * fk 1 ^ 3) - 27 * PowerSeries.X * fk 3 ^ 12
          = fk 3 ^ 3 * ((a * fk 1) ^ 3 - 27 * PowerSeries.X * fk 3 ^ 9) := by ring
        _ = fk 1 ^ 12 := hsub
    rw [← h1]; ring
  have hf3 : psMod 3 (fk 3 ^ 12) (fk 1 ^ 36) := by
    have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 12
    rw [← pow_mul] at h; exact h
  have h27 : psMod 81 (27 * PowerSeries.X * fk 3 ^ 12) (27 * PowerSeries.X * fk 1 ^ 36) := by
    have h := psMod_int_mul_left 27 (psMod_mul_left PowerSeries.X hf3)
    have hL : ((27 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 3 ^ 12) = 27 * PowerSeries.X * fk 3 ^ 12 := by simp; ring
    have hR : ((27 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 36) = 27 * PowerSeries.X * fk 1 ^ 36 := by simp; ring
    rw [hL, hR] at h
    simpa [show (27 : ℤ) * 3 = 81 by norm_num] using h
  have hm : psMod 81 (fk 3 ^ 3 * (a ^ 3 * fk 1 ^ 3))
      (fk 1 ^ 12 + 27 * PowerSeries.X * fk 1 ^ 36) := by
    rw [heq]; exact psMod_add (psMod_refl 81 _) h27
  apply psMod_cancel_of_coeff_zero_eq_one (u := a ^ 3 * fk 1 ^ 3)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one borweinA_coeff_zero 3)
      (coeff_zero_pow_eq_one (fk_coeff_zero 1) 3))
  have hR : fk 1 ^ 9 * psInv a ^ 3 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) * (a ^ 3 * fk 1 ^ 3) =
      fk 1 ^ 12 + 27 * PowerSeries.X * fk 1 ^ 36 := by
    calc fk 1 ^ 9 * psInv a ^ 3 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) * (a ^ 3 * fk 1 ^ 3)
        = (fk 1 ^ 12 + 27 * PowerSeries.X * fk 1 ^ 36) * (psInv a * a) ^ 3 := by ring
      _ = fk 1 ^ 12 + 27 * PowerSeries.X * fk 1 ^ 36 := by rw [psInv_mul borweinA_coeff_zero]; ring
  rw [hR]; exact hm

lemma substPow_psInv {k : ℕ} (hk : 0 < k) {u : PowerSeries ℤ} (hu : u.coeff 0 = 1) :
    substPow k (psInv u) = psInv (substPow k u) := by
  have h0 : (substPow k u).coeff 0 = 1 := by
    rw [show (0 : ℕ) = k * 0 by ring, substPow_coeff_mul hk]; exact hu
  apply mul_left_cancel_of_coeff_zero_eq_one (u := substPow k u) h0
  rw [mul_psInv h0, ← substPow_mul hk, mul_psInv hu, substPow_one hk]

lemma fk6_cube_mod81 :
    psMod 81 (fk 6 ^ 3)
      (fk 2 ^ 9 * psInv (substPow 2 borweinA) ^ 3 * (1 + 27 * PowerSeries.X ^ 2 * fk 2 ^ 24)) := by
  have h := psMod_substPow 2 fk3_cube_mod81
  rw [substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_mul (by omega), substPow_mul (by omega),
    substPow_pow (by omega), substPow_fk (by omega) (by omega),
    substPow_pow (by omega), substPow_psInv (by omega) borweinA_coeff_zero,
    substPow_add, substPow_one (by omega),
    show (27 : PowerSeries ℤ) * PowerSeries.X * fk 1 ^ 24 =
      ((27 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 24) by simp; ring,
    substPow_int_mul (by omega), substPow_mul (by omega), substPow_X (by omega),
    substPow_pow (by omega), substPow_fk (by omega) (by omega)] at h
  simpa [mul_assoc] using h

lemma borweinA_mod3 : psMod 3 borweinA 1 := by
  rw [borweinA_eq_one_add_six_S]
  intro d
  have h : (1 + 6 * borweinS) - 1 = PowerSeries.C 3 * (2 * borweinS) := by simp; ring
  rw [← map_sub, h, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _

lemma psInv_borweinA_mod3 : psMod 3 (psInv borweinA) 1 := by
  apply psMod_cancel_of_coeff_zero_eq_one (u := borweinA) borweinA_coeff_zero
  rw [psInv_mul borweinA_coeff_zero, one_mul]
  exact psMod_symm borweinA_mod3

lemma psInv_borweinA2_mod3 : psMod 3 (psInv (substPow 2 borweinA)) 1 := by
  rw [← substPow_psInv (by omega) borweinA_coeff_zero]
  simpa [substPow_one (by omega : 0 < 2)] using psMod_substPow 2 psInv_borweinA_mod3

lemma psInv_borweinA_pow6_mod81 :
    psMod 81 (psInv borweinA ^ 6)
      (1 + 9 * (-4 * borweinS + 3 * borweinS ^ 2 - 3 * borweinS ^ 3)) := by
  let S := borweinS
  apply psMod_cancel_of_coeff_zero_eq_one (u := borweinA ^ 6)
    (coeff_zero_pow_eq_one borweinA_coeff_zero 6)
  rw [← mul_pow, psInv_mul borweinA_coeff_zero, one_pow, borweinA_eq_one_add_six_S]
  intro d
  have h : (1 : PowerSeries ℤ) - (1 + 9 * (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) * (1 + 6 * S) ^ 6 =
      PowerSeries.C 81 * (9 * S ^ 2 + 175 * S ^ 3 + 1512 * S ^ 4 + 6804 * S ^ 5 +
        15120 * S ^ 6 + 11664 * S ^ 7 + 15552 * S ^ 9) := by
    simp; ring
  rw [← map_sub, h, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 81 _

lemma psInv_borweinA_pow2_mod9 :
    psMod 9 (psInv borweinA ^ 2) (1 - 3 * borweinS) := by
  let S := borweinS
  apply psMod_cancel_of_coeff_zero_eq_one (u := borweinA ^ 2)
    (coeff_zero_pow_eq_one borweinA_coeff_zero 2)
  rw [← mul_pow, psInv_mul borweinA_coeff_zero, one_pow, borweinA_eq_one_add_six_S]
  intro d
  have h : (1 : PowerSeries ℤ) - (1 - 3 * S) * (1 + 6 * S) ^ 2 =
      PowerSeries.C 9 * (-S + 12 * S ^ 3) := by simp; ring
  rw [← map_sub, h, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 9 _

lemma psInv_borweinA_pow10_mod9 :
    psMod 9 (psInv borweinA ^ 10) (1 + 3 * borweinS) := by
  let S := borweinS
  have h := psMod_pow psInv_borweinA_pow2_mod9 5
  rw [← pow_mul] at h
  refine psMod_trans h ?_
  intro d
  have hx : (1 - 3 * S) ^ 5 - (1 + 3 * S) =
      PowerSeries.C 9 * (-2 * S + 10 * S ^ 2 - 30 * S ^ 3 + 45 * S ^ 4 - 27 * S ^ 5) := by
    simp; ring
  rw [← map_sub, hx, PowerSeries.coeff_C_mul]
  exact dvd_mul_right 9 _

lemma f0_mod81 :
    let a := borweinA
    let a2 := substPow 2 borweinA
    let u := 1 + 27 * PowerSeries.X * fk 1 ^ 24
    let v := 1 + 27 * PowerSeries.X ^ 2 * fk 2 ^ 24
    psMod 81 (extract3 0 (Akps 3))
      (psInv (fk 1) ^ 4 * fk 2 ^ 2 * psInv a * psInv a2 * u * v +
       9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 10 * psInv a ^ 5 * psInv a2 ^ 5) := by
  intro a a2 u v
  have hJ0 : extract3 0 jacobiCube = a * fk 1 := borweinA_mul_fk1.symm
  have hJ02 : substPow 2 (extract3 0 jacobiCube) = a2 * fk 2 := by
    rw [hJ0, substPow_mul (by omega), substPow_fk (by omega) (by omega)]
  have hex := extract3_0_Akps3_exact
  dsimp only at hex
  rw [hJ02, hJ0] at hex
  have hf3 : psMod 81 (fk 3 ^ 3) (fk 1 ^ 9 * psInv a ^ 3 * u) := fk3_cube_mod81
  have hf6 : psMod 81 (fk 6 ^ 3) (fk 2 ^ 9 * psInv a2 ^ 3 * v) := fk6_cube_mod81
  have ha0 : a.coeff 0 = 1 := borweinA_coeff_zero
  have ha20 : a2.coeff 0 = 1 := by
    dsimp only [a2]; rw [show (0 : ℕ) = 2 * 0 by ring, substPow_coeff_mul (by omega)]; exact ha0
  have hT1 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * ((a * fk 1) ^ 2 * (a2 * fk 2) ^ 2))
      (fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v) := by
    have h1 := psMod_mul_right ((a * fk 1) ^ 2 * (a2 * fk 2) ^ 2) (psMod_mul hf3 hf6)
    have hr : (fk 1 ^ 9 * psInv a ^ 3 * u * (fk 2 ^ 9 * psInv a2 ^ 3 * v)) * ((a * fk 1) ^ 2 * (a2 * fk 2) ^ 2) =
        fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v := by
      calc (fk 1 ^ 9 * psInv a ^ 3 * u * (fk 2 ^ 9 * psInv a2 ^ 3 * v)) * ((a * fk 1) ^ 2 * (a2 * fk 2) ^ 2)
          = fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v * (psInv a * a) ^ 2 * (psInv a2 * a2) ^ 2 := by ring
        _ = fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v := by
            rw [psInv_mul ha0, psInv_mul ha20]; ring
    rw [hr] at h1; exact h1
  have hf3_9 : psMod 9 (fk 3 ^ 3) (fk 1 ^ 9 * psInv a ^ 3) := by
    have h := psMod_of_dvd (by norm_num : (9 : ℤ) ∣ 81) hf3
    refine psMod_trans h ?_
    intro d
    have hx : fk 1 ^ 9 * psInv a ^ 3 * u - fk 1 ^ 9 * psInv a ^ 3 =
        PowerSeries.C 9 * (3 * PowerSeries.X * fk 1 ^ 33 * psInv a ^ 3) := by
      dsimp only [u]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 9 _
  have hf6_9 : psMod 9 (fk 6 ^ 3) (fk 2 ^ 9 * psInv a2 ^ 3) := by
    have h := psMod_of_dvd (by norm_num : (9 : ℤ) ∣ 81) hf6
    refine psMod_trans h ?_
    intro d
    have hx : fk 2 ^ 9 * psInv a2 ^ 3 * v - fk 2 ^ 9 * psInv a2 ^ 3 =
        PowerSeries.C 9 * (3 * PowerSeries.X ^ 2 * fk 2 ^ 33 * psInv a2 ^ 3) := by
      dsimp only [v]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 9 _
  have hT2 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * (a2 * fk 2) * fk 6 ^ 3))
      (9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5) := by
    have h9 : psMod 9 ((fk 3 ^ 3) ^ 2 * (fk 6 ^ 3) ^ 2 * (PowerSeries.X * (a * fk 1) * (a2 * fk 2)))
        (PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5) := by
      have hm := psMod_mul_right (PowerSeries.X * (a * fk 1) * (a2 * fk 2))
        (psMod_mul (psMod_pow hf3_9 2) (psMod_pow hf6_9 2))
      have hr : (fk 1 ^ 9 * psInv a ^ 3) ^ 2 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 2 *
            (PowerSeries.X * (a * fk 1) * (a2 * fk 2)) =
          PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 := by
        calc (fk 1 ^ 9 * psInv a ^ 3) ^ 2 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 2 *
              (PowerSeries.X * (a * fk 1) * (a2 * fk 2))
            = PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 *
              (psInv a * a) * (psInv a2 * a2) := by ring
          _ = PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 := by
              rw [psInv_mul ha0, psInv_mul ha20]; ring
      rw [hr] at hm; exact hm
    have h81 := psMod_int_mul_left 9 h9
    have hL : ((9 : ℤ) : PowerSeries ℤ) * ((fk 3 ^ 3) ^ 2 * (fk 6 ^ 3) ^ 2 * (PowerSeries.X * (a * fk 1) * (a2 * fk 2))) =
        (fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * (a * fk 1) * fk 3 ^ 3 * (a2 * fk 2) * fk 6 ^ 3) := by simp; ring
    have hR : ((9 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5) =
        9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 := by simp; ring
    rw [hL, hR] at h81
    simpa [show (9 : ℤ) * 9 = 81 by norm_num] using h81
  have hT3 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * (81 * PowerSeries.X ^ 2 * fk 3 ^ 6 * fk 6 ^ 6)) 0 := by
    intro d
    have hx : (fk 3 ^ 3 * fk 6 ^ 3) * (81 * PowerSeries.X ^ 2 * fk 3 ^ 6 * fk 6 ^ 6) =
        PowerSeries.C 81 * (PowerSeries.X ^ 2 * fk 3 ^ 9 * fk 6 ^ 9) := by simp; ring
    rw [hx, map_zero, sub_zero, PowerSeries.coeff_C_mul]; exact dvd_mul_right 81 _
  have hsum : psMod 81 (extract3 0 (Akps 3) * (fk 1 ^ 15 * fk 2 ^ 9))
      (fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v +
       9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5) := by
    rw [hex, mul_add, mul_add]
    simpa [add_zero] using psMod_add (psMod_add hT1 hT2) hT3
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 15 * fk 2 ^ 9)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 15)
      (coeff_zero_pow_eq_one (fk_coeff_zero 2) 9))
  have hR : (psInv (fk 1) ^ 4 * fk 2 ^ 2 * psInv a * psInv a2 * u * v +
             9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 10 * psInv a ^ 5 * psInv a2 ^ 5) *
            (fk 1 ^ 15 * fk 2 ^ 9) =
      fk 1 ^ 11 * fk 2 ^ 11 * psInv a * psInv a2 * u * v +
      9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 := by
    have hinv : psInv (fk 1) ^ 4 * fk 1 ^ 15 = fk 1 ^ 11 := by
      calc psInv (fk 1) ^ 4 * fk 1 ^ 15 = (psInv (fk 1) * fk 1) ^ 4 * fk 1 ^ 11 := by ring
        _ = fk 1 ^ 11 := by rw [psInv_fk_mul 1]; ring
    calc (psInv (fk 1) ^ 4 * fk 2 ^ 2 * psInv a * psInv a2 * u * v +
          9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 10 * psInv a ^ 5 * psInv a2 ^ 5) *
          (fk 1 ^ 15 * fk 2 ^ 9)
        = (psInv (fk 1) ^ 4 * fk 1 ^ 15) * fk 2 ^ 11 * psInv a * psInv a2 * u * v +
          9 * PowerSeries.X * fk 1 ^ 19 * fk 2 ^ 19 * psInv a ^ 5 * psInv a2 ^ 5 := by ring
      _ = _ := by rw [hinv]
  rw [hR]; exact hsum

lemma e1_mod81 :
    let a := borweinA
    let a2 := substPow 2 borweinA
    let u := 1 + 27 * PowerSeries.X * fk 1 ^ 24
    let v := 1 + 27 * PowerSeries.X ^ 2 * fk 2 ^ 24
    psMod 81 e1Series560D
      (fk 1 ^ 4 * fk 2 ^ 2 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
       3 * PowerSeries.X * psInv (fk 1) ^ 4 * fk 2 ^ 18 * psInv a * psInv a2 ^ 9 +
       9 * PowerSeries.X * fk 1 ^ 12 * fk 2 ^ 10 * psInv a ^ 9 * psInv a2 ^ 5) := by
  intro a a2 u v
  have hJ0 : extract3 0 jacobiCube = a * fk 1 := borweinA_mul_fk1.symm
  have hJ02 : substPow 2 (extract3 0 jacobiCube) = a2 * fk 2 := by
    rw [hJ0, substPow_mul (by omega), substPow_fk (by omega) (by omega)]
  have hex := extract3_1_Akps3_exact
  dsimp only at hex
  rw [← three_mul_e1Series560D, hJ02, hJ0] at hex
  have heq : e1Series560D * (fk 1 ^ 15 * fk 2 ^ 9) =
      (fk 3 ^ 3 * fk 6 ^ 3) *
        ((a * fk 1) * fk 3 ^ 3 * (a2 * fk 2) ^ 2 +
         3 * PowerSeries.X * (a * fk 1) ^ 2 * fk 6 ^ 6 +
         9 * PowerSeries.X * fk 3 ^ 6 * (a2 * fk 2) * fk 6 ^ 3) := by
    ext d
    have hd := congr_arg (PowerSeries.coeff d) hex
    rw [mul_assoc (3 : PowerSeries ℤ), C_three_mul, PowerSeries.coeff_C_mul,
      C_three_mul, PowerSeries.coeff_C_mul] at hd
    omega
  have hf3 : psMod 81 (fk 3 ^ 3) (fk 1 ^ 9 * psInv a ^ 3 * u) := fk3_cube_mod81
  have hf6 : psMod 81 (fk 6 ^ 3) (fk 2 ^ 9 * psInv a2 ^ 3 * v) := fk6_cube_mod81
  have ha0 : a.coeff 0 = 1 := borweinA_coeff_zero
  have ha20 : a2.coeff 0 = 1 := by
    dsimp only [a2]; rw [show (0 : ℕ) = 2 * 0 by ring, substPow_coeff_mul (by omega)]; exact ha0
  have hf3_27 : psMod 27 (fk 3 ^ 3) (fk 1 ^ 9 * psInv a ^ 3) := by
    have h := psMod_of_dvd (by norm_num : (27 : ℤ) ∣ 81) hf3
    refine psMod_trans h ?_
    intro d
    have hx : fk 1 ^ 9 * psInv a ^ 3 * u - fk 1 ^ 9 * psInv a ^ 3 =
        PowerSeries.C 27 * (PowerSeries.X * fk 1 ^ 33 * psInv a ^ 3) := by
      dsimp only [u]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 27 _
  have hf6_27 : psMod 27 (fk 6 ^ 3) (fk 2 ^ 9 * psInv a2 ^ 3) := by
    have h := psMod_of_dvd (by norm_num : (27 : ℤ) ∣ 81) hf6
    refine psMod_trans h ?_
    intro d
    have hx : fk 2 ^ 9 * psInv a2 ^ 3 * v - fk 2 ^ 9 * psInv a2 ^ 3 =
        PowerSeries.C 27 * (PowerSeries.X ^ 2 * fk 2 ^ 33 * psInv a2 ^ 3) := by
      dsimp only [v]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 27 _
  have hT1 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * ((a * fk 1) * fk 3 ^ 3 * (a2 * fk 2) ^ 2))
      (fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v) := by
    have hm := psMod_mul_right ((a * fk 1) * (a2 * fk 2) ^ 2)
      (psMod_mul (psMod_pow hf3 2) hf6)
    have hL : (fk 3 ^ 3) ^ 2 * fk 6 ^ 3 * ((a * fk 1) * (a2 * fk 2) ^ 2) =
        (fk 3 ^ 3 * fk 6 ^ 3) * ((a * fk 1) * fk 3 ^ 3 * (a2 * fk 2) ^ 2) := by ring
    have hR : (fk 1 ^ 9 * psInv a ^ 3 * u) ^ 2 * (fk 2 ^ 9 * psInv a2 ^ 3 * v) *
          ((a * fk 1) * (a2 * fk 2) ^ 2) =
        fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v := by
      calc (fk 1 ^ 9 * psInv a ^ 3 * u) ^ 2 * (fk 2 ^ 9 * psInv a2 ^ 3 * v) *
            ((a * fk 1) * (a2 * fk 2) ^ 2)
          = fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v *
            (psInv a * a) * (psInv a2 * a2) ^ 2 := by ring
        _ = _ := by rw [psInv_mul ha0, psInv_mul ha20]; ring
    rw [hL, hR] at hm; exact hm
  have hT2 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * (3 * PowerSeries.X * (a * fk 1) ^ 2 * fk 6 ^ 6))
      (3 * PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9) := by
    have hm := psMod_mul_right (PowerSeries.X * (a * fk 1) ^ 2)
      (psMod_mul hf3_27 (psMod_pow hf6_27 3))
    have hL : fk 3 ^ 3 * (fk 6 ^ 3) ^ 3 * (PowerSeries.X * (a * fk 1) ^ 2) =
        (fk 3 ^ 3 * fk 6 ^ 3) * (PowerSeries.X * (a * fk 1) ^ 2 * fk 6 ^ 6) := by ring
    have hR : fk 1 ^ 9 * psInv a ^ 3 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 3 * (PowerSeries.X * (a * fk 1) ^ 2) =
        PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 := by
      calc fk 1 ^ 9 * psInv a ^ 3 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 3 * (PowerSeries.X * (a * fk 1) ^ 2)
          = PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 * (psInv a * a) ^ 2 := by ring
        _ = _ := by rw [psInv_mul ha0]; ring
    rw [hL, hR] at hm
    have h81 := psMod_int_mul_left 3 hm
    have hL3 : ((3 : ℤ) : PowerSeries ℤ) * ((fk 3 ^ 3 * fk 6 ^ 3) * (PowerSeries.X * (a * fk 1) ^ 2 * fk 6 ^ 6)) =
        (fk 3 ^ 3 * fk 6 ^ 3) * (3 * PowerSeries.X * (a * fk 1) ^ 2 * fk 6 ^ 6) := by simp; ring
    have hR3 : ((3 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9) =
        3 * PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 := by simp; ring
    rw [hL3, hR3] at h81
    simpa [show (3 : ℤ) * 27 = 81 by norm_num] using h81
  have hT3 : psMod 81 ((fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * fk 3 ^ 6 * (a2 * fk 2) * fk 6 ^ 3))
      (9 * PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5) := by
    have hf3_9 := psMod_of_dvd (by norm_num : (9 : ℤ) ∣ 27) hf3_27
    have hf6_9 := psMod_of_dvd (by norm_num : (9 : ℤ) ∣ 27) hf6_27
    have hm := psMod_mul_right (PowerSeries.X * (a2 * fk 2))
      (psMod_mul (psMod_pow hf3_9 3) (psMod_pow hf6_9 2))
    have hL : (fk 3 ^ 3) ^ 3 * (fk 6 ^ 3) ^ 2 * (PowerSeries.X * (a2 * fk 2)) =
        (fk 3 ^ 3 * fk 6 ^ 3) * (PowerSeries.X * fk 3 ^ 6 * (a2 * fk 2) * fk 6 ^ 3) := by ring
    have hR : (fk 1 ^ 9 * psInv a ^ 3) ^ 3 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 2 * (PowerSeries.X * (a2 * fk 2)) =
        PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5 := by
      calc (fk 1 ^ 9 * psInv a ^ 3) ^ 3 * (fk 2 ^ 9 * psInv a2 ^ 3) ^ 2 * (PowerSeries.X * (a2 * fk 2))
          = PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5 * (psInv a2 * a2) := by ring
        _ = _ := by rw [psInv_mul ha20]; ring
    rw [hL, hR] at hm
    have h81 := psMod_int_mul_left 9 hm
    have hL9 : ((9 : ℤ) : PowerSeries ℤ) * ((fk 3 ^ 3 * fk 6 ^ 3) * (PowerSeries.X * fk 3 ^ 6 * (a2 * fk 2) * fk 6 ^ 3)) =
        (fk 3 ^ 3 * fk 6 ^ 3) * (9 * PowerSeries.X * fk 3 ^ 6 * (a2 * fk 2) * fk 6 ^ 3) := by simp; ring
    have hR9 : ((9 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5) =
        9 * PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5 := by simp; ring
    rw [hL9, hR9] at h81
    simpa [show (9 : ℤ) * 9 = 81 by norm_num] using h81
  have hsum : psMod 81 (e1Series560D * (fk 1 ^ 15 * fk 2 ^ 9))
      (fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
       3 * PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 +
       9 * PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5) := by
    rw [heq, mul_add, mul_add]
    exact psMod_add (psMod_add hT1 hT2) hT3
  apply psMod_cancel_of_coeff_zero_eq_one (u := fk 1 ^ 15 * fk 2 ^ 9)
    (coeff_zero_mul_eq_one (coeff_zero_pow_eq_one (fk_coeff_zero 1) 15)
      (coeff_zero_pow_eq_one (fk_coeff_zero 2) 9))
  have hR : (fk 1 ^ 4 * fk 2 ^ 2 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
             3 * PowerSeries.X * psInv (fk 1) ^ 4 * fk 2 ^ 18 * psInv a * psInv a2 ^ 9 +
             9 * PowerSeries.X * fk 1 ^ 12 * fk 2 ^ 10 * psInv a ^ 9 * psInv a2 ^ 5) *
            (fk 1 ^ 15 * fk 2 ^ 9) =
      fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
      3 * PowerSeries.X * fk 1 ^ 11 * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 +
      9 * PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5 := by
    have hinv : psInv (fk 1) ^ 4 * fk 1 ^ 15 = fk 1 ^ 11 := by
      calc psInv (fk 1) ^ 4 * fk 1 ^ 15 = (psInv (fk 1) * fk 1) ^ 4 * fk 1 ^ 11 := by ring
        _ = fk 1 ^ 11 := by rw [psInv_fk_mul 1]; ring
    calc (fk 1 ^ 4 * fk 2 ^ 2 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
          3 * PowerSeries.X * psInv (fk 1) ^ 4 * fk 2 ^ 18 * psInv a * psInv a2 ^ 9 +
          9 * PowerSeries.X * fk 1 ^ 12 * fk 2 ^ 10 * psInv a ^ 9 * psInv a2 ^ 5) *
          (fk 1 ^ 15 * fk 2 ^ 9)
        = fk 1 ^ 19 * fk 2 ^ 11 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
          3 * PowerSeries.X * (psInv (fk 1) ^ 4 * fk 1 ^ 15) * fk 2 ^ 27 * psInv a * psInv a2 ^ 9 +
          9 * PowerSeries.X * fk 1 ^ 27 * fk 2 ^ 19 * psInv a ^ 9 * psInv a2 ^ 5 := by ring
      _ = _ := by rw [hinv]
  rw [hR]; exact hsum

lemma e2_mod27_inv :
    let a := borweinA
    let a2 := substPow 2 borweinA
    psMod 27 e2Series
      (psInv (fk 1) ^ 4 * fk 2 ^ 10 * psInv a * psInv a2 ^ 5 +
       3 * fk 1 ^ 12 * fk 2 ^ 2 * psInv a ^ 9 * psInv a2 +
       9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) := by
  intro a a2
  have ha0 : a.coeff 0 = 1 := borweinA_coeff_zero
  have ha20 : a2.coeff 0 = 1 := by
    dsimp only [a2]; rw [show (0 : ℕ) = 2 * 0 by ring, substPow_coeff_mul (by omega)]; exact ha0
  have ha9 : psMod 27 (a ^ 9) 1 := borweinA_pow9_mod27
  have ha2_9 : psMod 27 (a2 ^ 9) 1 := by
    have h := psMod_substPow 2 ha9
    rw [substPow_pow (by omega), substPow_one (by omega)] at h; exact h
  have h1 : psMod 27 (a ^ 8) (psInv a) := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := a) ha0
    rw [← pow_succ, psInv_mul ha0]; exact ha9
  have h2 : psMod 27 (a2 ^ 4) (psInv a2 ^ 5) := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := a2 ^ 5) (coeff_zero_pow_eq_one ha20 5)
    rw [← pow_add, ← mul_pow, psInv_mul ha20, one_pow]; exact ha2_9
  have h3 : psMod 27 (a2 ^ 8) (psInv a2) := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := a2) ha20
    rw [← pow_succ, psInv_mul ha20]; exact ha2_9
  have h4 : psMod 27 (psInv a ^ 9) 1 := by
    apply psMod_cancel_of_coeff_zero_eq_one (u := a ^ 9) (coeff_zero_pow_eq_one ha0 9)
    rw [← mul_pow, psInv_mul ha0, one_pow, one_mul]; exact psMod_symm ha9
  refine psMod_trans e2Series_mod27 ?_
  have hp1 := psMod_mul_left (fk 2 ^ 10 * psInv (fk 1) ^ 4) (psMod_mul h1 h2)
  have hp2 := psMod_mul_left (3 * fk 1 ^ 12 * fk 2 ^ 2)
    (psMod_trans (by simpa [one_mul] using h3) (psMod_mul_right (psInv a2) (psMod_symm h4)))
  have hsum := psMod_add (psMod_add hp1 hp2) (psMod_refl 27 (9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18))
  have hL : fk 2 ^ 10 * psInv (fk 1) ^ 4 * (a ^ 8 * a2 ^ 4) +
      3 * fk 1 ^ 12 * fk 2 ^ 2 * a2 ^ 8 + 9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18 =
      fk 2 ^ 10 * psInv (fk 1) ^ 4 * a ^ 8 * a2 ^ 4 +
      3 * fk 1 ^ 12 * fk 2 ^ 2 * a2 ^ 8 + 9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18 := by ring
  have hR : fk 2 ^ 10 * psInv (fk 1) ^ 4 * (psInv a * psInv a2 ^ 5) +
      3 * fk 1 ^ 12 * fk 2 ^ 2 * (psInv a ^ 9 * psInv a2) + 9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18 =
      psInv (fk 1) ^ 4 * fk 2 ^ 10 * psInv a * psInv a2 ^ 5 +
      3 * fk 1 ^ 12 * fk 2 ^ 2 * psInv a ^ 9 * psInv a2 + 9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18 := by ring
  rw [hL, hR] at hsum; exact hsum

-- Combine f0, e1, e2 into extract2 1 H560D mod 81

lemma H560D_mod81 :
    let a := borweinA
    let a2 := substPow 2 borweinA
    let v := 1 + 27 * PowerSeries.X ^ 2 * fk 2 ^ 24
    psMod 81 H560D
      (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2 +
       9 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 +
       54 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 +
       27 * PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4 +
       27 * PowerSeries.X ^ 2 * fk 2 ^ 28) := by
  intro a a2 v
  let u := 1 + 27 * PowerSeries.X * fk 1 ^ 24
  have hprod := psMod_mul_left 2 (psMod_mul f0_mod81 e1_mod81)
  have hsq := psMod_int_mul_left 3 (psMod_mul_left PowerSeries.X (psMod_pow e2_mod27_inv 2))
  rw [show (3 : ℤ) * 27 = 81 by norm_num] at hsq
  have hsum0 := psMod_add hprod hsq
  have hHL : 2 * (extract3 0 (Akps 3) * e1Series560D) +
      ((3 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * e2Series ^ 2) = H560D := by
    unfold H560D; simp; ring
  rw [hHL] at hsum0
  refine psMod_trans hsum0 ?_
  have hu3 : psMod 81 (u ^ 3) 1 := by
    intro d
    have hx : u ^ 3 - 1 = PowerSeries.C 81 * (PowerSeries.X * fk 1 ^ 24 +
        27 * PowerSeries.X ^ 2 * fk 1 ^ 48 + 243 * PowerSeries.X ^ 3 * fk 1 ^ 72) := by
      dsimp only [u]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 81 _
  have hu1_27 : psMod 27 u 1 := by
    intro d
    have hx : u - 1 = PowerSeries.C 27 * (PowerSeries.X * fk 1 ^ 24) := by dsimp only [u]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 27 _
  have hv1_27 : psMod 27 v 1 := by
    intro d
    have hx : v - 1 = PowerSeries.C 27 * (PowerSeries.X ^ 2 * fk 2 ^ 24) := by dsimp only [v]; simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 27 _
  have ha3 : psMod 3 (psInv a) 1 := psInv_borweinA_mod3
  have ha23 : psMod 3 (psInv a2) 1 := psInv_borweinA2_mod3
  have h81_of_27 {p q : PowerSeries ℤ} (c : ℤ) (h : psMod 27 p q) :
      psMod 81 (((3 * c : ℤ) : PowerSeries ℤ) * p) (((3 * c : ℤ) : PowerSeries ℤ) * q) := by
    have h1 := psMod_int_mul_left (3 * c) h
    have h2 := psMod_of_dvd (show (81 : ℤ) ∣ (3 * c) * 27 by exact ⟨c, by ring⟩) h1
    exact h2
  have h81_of_3 {p q : PowerSeries ℤ} (c : ℤ) (h : psMod 3 p q) :
      psMod 81 (((27 * c : ℤ) : PowerSeries ℤ) * p) (((27 * c : ℤ) : PowerSeries ℤ) * q) := by
    have h1 := psMod_int_mul_left (27 * c) h
    have h2 := psMod_of_dvd (show (81 : ℤ) ∣ (27 * c) * 3 by exact ⟨c, by ring⟩) h1
    exact h2
  have hf1_inv4 : psInv (fk 1) ^ 4 * fk 1 ^ 4 = 1 := by
    rw [← mul_pow, psInv_fk_mul 1, one_pow]
  have hf1_inv4_12 : psInv (fk 1) ^ 4 * fk 1 ^ 12 = fk 1 ^ 8 := by
    calc psInv (fk 1) ^ 4 * fk 1 ^ 12 = (psInv (fk 1) * fk 1) ^ 4 * fk 1 ^ 8 := by ring
      _ = fk 1 ^ 8 := by rw [psInv_fk_mul 1]; ring
  have hbig :
      2 * ((psInv (fk 1) ^ 4 * fk 2 ^ 2 * psInv a * psInv a2 * u * v +
            9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 10 * psInv a ^ 5 * psInv a2 ^ 5) *
           (fk 1 ^ 4 * fk 2 ^ 2 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
            3 * PowerSeries.X * psInv (fk 1) ^ 4 * fk 2 ^ 18 * psInv a * psInv a2 ^ 9 +
            9 * PowerSeries.X * fk 1 ^ 12 * fk 2 ^ 10 * psInv a ^ 9 * psInv a2 ^ 5)) +
      ((3 : ℤ) : PowerSeries ℤ) * (PowerSeries.X *
        (psInv (fk 1) ^ 4 * fk 2 ^ 10 * psInv a * psInv a2 ^ 5 +
         3 * fk 1 ^ 12 * fk 2 ^ 2 * psInv a ^ 9 * psInv a2 +
         9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) ^ 2) =
      (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2) * u ^ 3 +
      ((((3 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 * (u * v))) +
       3 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10) +
      ((((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * (psInv a ^ 10 * psInv a2 ^ 6))) +
       (((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * (u * v - 1))) +
       (((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * (u ^ 2 * v - 1)))) +
      (((27 * 1 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4 * (psInv a ^ 18 * psInv a2 ^ 2))) +
      ((((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * (psInv a ^ 6 * psInv a2 ^ 14))) +
       (((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * (psInv a * psInv a2 ^ 5)))) +
      PowerSeries.C 81 * (
        2 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 14 * psInv a2 ^ 10 +
        2 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 9 * psInv a2 +
        3 * PowerSeries.X ^ 3 * fk 1 ^ 8 * fk 2 ^ 36) := by
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_one, map_ofNat]
    calc 2 * ((psInv (fk 1) ^ 4 * fk 2 ^ 2 * psInv a * psInv a2 * u * v +
              9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 10 * psInv a ^ 5 * psInv a2 ^ 5) *
             (fk 1 ^ 4 * fk 2 ^ 2 * psInv a ^ 5 * psInv a2 * u ^ 2 * v +
              3 * PowerSeries.X * psInv (fk 1) ^ 4 * fk 2 ^ 18 * psInv a * psInv a2 ^ 9 +
              9 * PowerSeries.X * fk 1 ^ 12 * fk 2 ^ 10 * psInv a ^ 9 * psInv a2 ^ 5)) +
        3 * (PowerSeries.X *
          (psInv (fk 1) ^ 4 * fk 2 ^ 10 * psInv a * psInv a2 ^ 5 +
           3 * fk 1 ^ 12 * fk 2 ^ 2 * psInv a ^ 9 * psInv a2 +
           9 * PowerSeries.X * fk 1 ^ 4 * fk 2 ^ 18) ^ 2)
        = (psInv (fk 1) ^ 4 * fk 1 ^ 4) * (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * u ^ 3 * v ^ 2 +
            54 * PowerSeries.X ^ 2 * fk 2 ^ 28 * psInv a ^ 6 * psInv a2 ^ 14 +
            54 * PowerSeries.X ^ 2 * fk 2 ^ 28 * psInv a * psInv a2 ^ 5) +
          (psInv (fk 1) ^ 4 * fk 1 ^ 12) * (18 * PowerSeries.X * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * u * v +
            18 * PowerSeries.X * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6) +
          (6 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 * u * v +
           3 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 +
           18 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * u ^ 2 * v +
           27 * PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4 * psInv a ^ 18 * psInv a2 ^ 2 +
           162 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 14 * psInv a2 ^ 10 +
           162 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 9 * psInv a2 +
           243 * PowerSeries.X ^ 3 * fk 1 ^ 8 * fk 2 ^ 36) := by ring
      _ = _ := by rw [hf1_inv4, hf1_inv4_12]; ring
  rw [hbig]
  have hA : psMod 81 ((2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2) * u ^ 3)
      (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2) := by
    simpa [mul_one] using psMod_mul_left (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2) hu3
  have hB : psMod 81
      ((((3 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 * (u * v))) +
       3 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10)
      (9 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10) := by
    have huv : psMod 27 (u * v) 1 := by simpa [mul_one] using psMod_mul hu1_27 hv1_27
    have h1 := h81_of_27 2 (psMod_mul_left (PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10) huv)
    have h2 := psMod_add h1 (psMod_refl 81 (3 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10))
    have hr : ((3 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 * 1) +
        3 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 =
        9 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 := by simp; ring
    rw [hr] at h2; exact h2
  have hC : psMod 81
      ((((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * (psInv a ^ 10 * psInv a2 ^ 6))) +
       (((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * (u * v - 1))) +
       (((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * (u ^ 2 * v - 1))))
      (54 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12) := by
    have ha106 : psMod 3 (psInv a ^ 10 * psInv a2 ^ 6) 1 := by
      simpa [one_pow, mul_one] using psMod_mul (psMod_pow ha3 10) (psMod_pow ha23 6)
    have hc1 := h81_of_3 2 (psMod_mul_left (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12) ha106)
    have huv0 : psMod 27 (u * v - 1) 0 := by
      have h := psMod_sub (by simpa [mul_one] using psMod_mul hu1_27 hv1_27) (psMod_refl 27 (1 : PowerSeries ℤ))
      simpa using h
    have hu2v0 : psMod 27 (u ^ 2 * v - 1) 0 := by
      have h := psMod_sub (by simpa [one_pow, mul_one] using psMod_mul (psMod_pow hu1_27 2) hv1_27) (psMod_refl 27 (1 : PowerSeries ℤ))
      simpa using h
    have hc2 := h81_of_27 6 (psMod_mul_left (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6) huv0)
    have hc3 := h81_of_27 6 (psMod_mul_left (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6) hu2v0)
    have htot := psMod_add (psMod_add hc1 hc2) hc3
    have hr : ((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * 1) +
        ((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * 0) +
        ((3 * 6 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 * psInv a ^ 10 * psInv a2 ^ 6 * 0) =
        54 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 := by simp; ring
    rw [hr] at htot; exact htot
  have hD : psMod 81 (((27 * 1 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4 * (psInv a ^ 18 * psInv a2 ^ 2)))
      (27 * PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4) := by
    have ha182 : psMod 3 (psInv a ^ 18 * psInv a2 ^ 2) 1 := by
      simpa [one_pow, mul_one] using psMod_mul (psMod_pow ha3 18) (psMod_pow ha23 2)
    have h := h81_of_3 1 (psMod_mul_left (PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4) ha182)
    simpa [mul_assoc] using h
  have hE : psMod 81
      ((((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * (psInv a ^ 6 * psInv a2 ^ 14))) +
       (((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * (psInv a * psInv a2 ^ 5))))
      (27 * PowerSeries.X ^ 2 * fk 2 ^ 28) := by
    have he1 : psMod 3 (psInv a ^ 6 * psInv a2 ^ 14) 1 := by
      simpa [one_pow, mul_one] using psMod_mul (psMod_pow ha3 6) (psMod_pow ha23 14)
    have he2 : psMod 3 (psInv a * psInv a2 ^ 5) 1 := by
      simpa [one_pow, mul_one] using psMod_mul ha3 (psMod_pow ha23 5)
    have h1 := h81_of_3 2 (psMod_mul_left (PowerSeries.X ^ 2 * fk 2 ^ 28) he1)
    have h2 := h81_of_3 2 (psMod_mul_left (PowerSeries.X ^ 2 * fk 2 ^ 28) he2)
    refine psMod_trans (psMod_add h1 h2) ?_
    intro d
    have hx : ((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * 1) +
        ((27 * 2 : ℤ) : PowerSeries ℤ) * (PowerSeries.X ^ 2 * fk 2 ^ 28 * 1) - 27 * PowerSeries.X ^ 2 * fk 2 ^ 28 =
        PowerSeries.C 81 * (PowerSeries.X ^ 2 * fk 2 ^ 28) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 81 _
  have hF : psMod 81 (PowerSeries.C 81 * (
        2 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 14 * psInv a2 ^ 10 +
        2 * PowerSeries.X ^ 2 * fk 1 ^ 16 * fk 2 ^ 20 * psInv a ^ 9 * psInv a2 +
        3 * PowerSeries.X ^ 3 * fk 1 ^ 8 * fk 2 ^ 36)) 0 := by
    intro d; rw [map_zero, sub_zero, PowerSeries.coeff_C_mul]; exact dvd_mul_right 81 _
  simpa [add_zero] using psMod_add (psMod_add (psMod_add (psMod_add (psMod_add hA hB) hC) hD) hE) hF

lemma extract2_1_H560D_mod81 :
    let S := borweinS
    let a := borweinA
    psMod 81 (extract2 1 H560D)
      (9 * (
        2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) +
        fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2) +
        6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) +
        3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24))) := by
  intro S a
  let a2 := substPow 2 borweinA
  let v := 1 + 27 * PowerSeries.X ^ 2 * fk 2 ^ 24
  have hex := extract2_psMod (r := 1) H560D_mod81
  simp only [extract2_add] at hex
  have hP1 : psMod 81 (extract2 1 (2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2))
      (9 * (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3))) := by
    have hv_even : v = substPow 2 (1 + 27 * PowerSeries.X * fk 1 ^ 24) := by
      dsimp only [v]
      rw [substPow_add, substPow_one (by omega),
        show (27 : PowerSeries ℤ) * PowerSeries.X * fk 1 ^ 24 =
          ((27 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 24) by simp; ring,
        substPow_int_mul (by omega), substPow_mul (by omega), substPow_X (by omega),
        substPow_pow (by omega), substPow_fk (by omega) (by omega)]
      simp; ring
    have heven : 2 * fk 2 ^ 4 * psInv a ^ 6 * psInv a2 ^ 2 * v ^ 2 =
        substPow 2 (2 * fk 1 ^ 4 * psInv a ^ 2 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) ^ 2) * psInv a ^ 6 := by
      rw [show (2 : PowerSeries ℤ) * fk 1 ^ 4 * psInv a ^ 2 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) ^ 2 =
          ((2 : ℤ) : PowerSeries ℤ) * (fk 1 ^ 4 * psInv a ^ 2 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) ^ 2) by simp; ring,
        substPow_int_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
        substPow_pow (by omega), substPow_fk (by omega) (by omega),
        substPow_pow (by omega), substPow_psInv (by omega) borweinA_coeff_zero,
        substPow_pow (by omega), ← hv_even]
      simp; ring
    rw [heven, extract2_substPow2_mul (by omega)]
    have h1 := psMod_mul_left (2 * fk 1 ^ 4 * psInv a ^ 2 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) ^ 2)
      (extract2_psMod (r := 1) psInv_borweinA_pow6_mod81)
    have hex1 : extract2 1 (1 + 9 * (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) =
        9 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) := by
      rw [extract2_add, show (1 : PowerSeries ℤ) = substPow 2 1 by rw [substPow_one (by omega)],
        extract2_1_substPow2, zero_add,
        show (9 : PowerSeries ℤ) * (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) =
          PowerSeries.C 9 * (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) by simp,
        extract2_C_mul]
      simp
    rw [hex1] at h1
    refine psMod_trans h1 ?_
    intro d
    have hx : 2 * fk 1 ^ 4 * psInv a ^ 2 * (1 + 27 * PowerSeries.X * fk 1 ^ 24) ^ 2 *
          (9 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) -
        9 * (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) =
        PowerSeries.C 81 * (2 * fk 1 ^ 4 * psInv a ^ 2 *
          (6 * PowerSeries.X * fk 1 ^ 24 + 81 * PowerSeries.X ^ 2 * fk 1 ^ 48) *
          extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 81 _
  have hP2 : extract2 1 (9 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10) =
      9 * (fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2)) := by
    have hre : 9 * PowerSeries.X * psInv (fk 1) ^ 8 * fk 2 ^ 20 * psInv a ^ 2 * psInv a2 ^ 10 =
        PowerSeries.C 9 * (PowerSeries.X * (substPow 2 (fk 1 ^ 20 * psInv a ^ 10) *
          (psInv (fk 1) ^ 8 * psInv a ^ 2))) := by
      rw [substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
        substPow_pow (by omega), substPow_psInv (by omega) borweinA_coeff_zero]
      simp; ring
    rw [hre, extract2_C_mul, extract2_1_X_mul, extract2_substPow2_mul (by omega)]
    simp
  have hP3 : extract2 1 (54 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12) =
      9 * (6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8)) := by
    have hre : 54 * PowerSeries.X * fk 1 ^ 8 * fk 2 ^ 12 =
        PowerSeries.C 54 * (PowerSeries.X * (substPow 2 (fk 1 ^ 12) * fk 1 ^ 8)) := by
      rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]; simp; ring
    rw [hre, extract2_C_mul, extract2_1_X_mul, extract2_substPow2_mul (by omega)]
    simp; ring
  have hP4 : extract2 1 (27 * PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4) =
      9 * (3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) := by
    have hre : 27 * PowerSeries.X * fk 1 ^ 24 * fk 2 ^ 4 =
        PowerSeries.C 27 * (PowerSeries.X * (substPow 2 (fk 1 ^ 4) * fk 1 ^ 24)) := by
      rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]; simp; ring
    rw [hre, extract2_C_mul, extract2_1_X_mul, extract2_substPow2_mul (by omega)]
    simp; ring
  have hP5 : extract2 1 (27 * PowerSeries.X ^ 2 * fk 2 ^ 28) = 0 := by
    have hre : 27 * PowerSeries.X ^ 2 * fk 2 ^ 28 =
        substPow 2 (((27 : ℤ) : PowerSeries ℤ) * (PowerSeries.X * fk 1 ^ 28)) := by
      rw [substPow_int_mul (by omega), substPow_mul (by omega), substPow_X (by omega),
        substPow_pow (by omega), substPow_fk (by omega) (by omega)]
      simp; ring
    rw [hre, extract2_1_substPow2]
  rw [hP2, hP3, hP4, hP5, add_zero] at hex
  refine psMod_trans hex ?_
  have htot := psMod_add (psMod_add (psMod_add hP1
      (psMod_refl 81 (9 * (fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2)))))
      (psMod_refl 81 (9 * (6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8)))))
      (psMod_refl 81 (9 * (3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24))))
  have hR : 9 * (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3)) +
      9 * (fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2)) +
      9 * (6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8)) +
      9 * (3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) =
      9 * (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) +
           fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2) +
           6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) +
           3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) := by ring
  rw [hR] at htot; exact htot

-- Inner 4-term sum mod 9

lemma T3_add_T4_mod9 :
    psMod 9 (6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) + 3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) 0 := by
  have hE8 : psMod 3 (extract2 0 (fk 1 ^ 8)) (fk 1 ^ 4) := by
    rw [← extract2_0_fk1_pow8_eq]; exact E4_sq_add_X_O4_sq_mod3
  have hE24 : psMod 3 (extract2 0 (fk 1 ^ 24)) (fk 1 ^ 12) := by
    let E8 := extract2 0 (fk 1 ^ 8)
    let O8 := extract2 1 (fk 1 ^ 8)
    have h8 : fk 1 ^ 8 = substPow 2 E8 + PowerSeries.X * substPow 2 O8 :=
      ps_eq_substPow2_extract2 (fk 1 ^ 8)
    have hcube : psMod 3 (fk 1 ^ 24) (substPow 2 (E8 ^ 3) + PowerSeries.X ^ 3 * substPow 2 (O8 ^ 3)) := by
      rw [show fk 1 ^ 24 = (fk 1 ^ 8) ^ 3 by ring, h8]
      have hc := psMod3_add_cube (substPow 2 E8) (PowerSeries.X * substPow 2 O8)
      rw [← substPow_pow (by omega), mul_pow, ← substPow_pow (by omega)] at hc
      exact hc
    have hex := extract2_psMod (r := 0) hcube
    rw [extract2_add, extract2_0_substPow2,
      show PowerSeries.X ^ 3 * substPow 2 (O8 ^ 3) = PowerSeries.X * substPow 2 (PowerSeries.X * O8 ^ 3) by
        rw [substPow_mul (by omega), substPow_X (by omega)]; ring,
      extract2_0_X_mul, extract2_1_substPow2, mul_zero, add_zero] at hex
    exact psMod_trans hex (by simpa [← pow_mul] using psMod_pow hE8 3)
  have h3 : psMod 3 (2 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) + fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) 0 := by
    have h1 := psMod_mul_left (2 * fk 1 ^ 12) hE8
    have h2 := psMod_mul_left (fk 1 ^ 4) hE24
    refine psMod_trans (psMod_add h1 h2) ?_
    intro d
    have hx : 2 * fk 1 ^ 12 * fk 1 ^ 4 + fk 1 ^ 4 * fk 1 ^ 12 - 0 =
        PowerSeries.C 3 * fk 1 ^ 16 := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _
  have h9 := psMod_int_mul_left 3 h3
  have hL : ((3 : ℤ) : PowerSeries ℤ) * (2 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) + fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) =
      6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) + 3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24) := by simp; ring
  rw [hL, mul_zero] at h9
  simpa [show (3 : ℤ) * 3 = 9 by norm_num] using h9

lemma extract2_1_fk1_pow4_W_mod9 :
    psMod 9 (extract2 1 (fk 1 ^ 4 * (psi * substPow 3 psi))) (-3 * fk 1 ^ 4 * fk 2 ^ 8) := by
  let W := psi * substPow 3 psi
  have hre : fk 1 ^ 4 * W = substPow 2 (fk 1 ^ 2 * fk 3 ^ 2) * (fk 1 ^ 3 * psInv (fk 3)) := by
    rw [substPow_mul (by omega), substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
    calc fk 1 ^ 4 * W
        = fk 1 ^ 3 * (W * (fk 1 * fk 3)) * psInv (fk 3) := by
          calc fk 1 ^ 4 * W = fk 1 ^ 4 * W * (fk 3 * psInv (fk 3)) := by rw [fk_mul_inv 3, mul_one]
            _ = fk 1 ^ 3 * (W * (fk 1 * fk 3)) * psInv (fk 3) := by ring
      _ = fk 1 ^ 3 * (fk 2 ^ 2 * fk 6 ^ 2) * psInv (fk 3) := by rw [W_mul_fk1_fk3]
      _ = fk 2 ^ 2 * fk 6 ^ 2 * (fk 1 ^ 3 * psInv (fk 3)) := by ring
  rw [hre, extract2_substPow2_mul (by omega)]
  have h1 := psMod_mul_left (fk 1 ^ 2 * fk 3 ^ 2) extract2_1_fk1_cube_div_fk3_mod9
  refine psMod_trans h1 ?_
  have hf3 : psMod 3 (fk 3 ^ 2) (fk 1 ^ 6) := by
    have h := psMod_pow (psMod_symm (psMod_fk_cube (k := 1) (by omega))) 2
    rw [← pow_mul] at h; exact h
  have hm3 : psMod 3 (fk 1 ^ 2 * fk 3 ^ 2 * W) (fk 1 ^ 4 * fk 2 ^ 8) := by
    have ha := psMod_mul_right W (psMod_mul_left (fk 1 ^ 2) hf3)
    have hr : fk 1 ^ 2 * fk 1 ^ 6 * W = fk 1 ^ 4 * (fk 1 ^ 4 * W) := by ring
    rw [hr] at ha
    exact psMod_trans ha (psMod_mul_left (fk 1 ^ 4) fk1_pow4_W_mod3)
  have hm9 := psMod_int_mul_left (-3) hm3
  have hL : ((-3 : ℤ) : PowerSeries ℤ) * (fk 1 ^ 2 * fk 3 ^ 2 * W) = fk 1 ^ 2 * fk 3 ^ 2 * (-3 * W) := by simp; ring
  have hR : ((-3 : ℤ) : PowerSeries ℤ) * (fk 1 ^ 4 * fk 2 ^ 8) = -3 * fk 1 ^ 4 * fk 2 ^ 8 := by simp; ring
  rw [hL, hR] at hm9
  exact psMod_of_dvd (show (9 : ℤ) ∣ (-3 : ℤ) * 3 by norm_num) hm9

lemma extract2_1_fk1_pow20_Em8_exact :
    extract2 1 (fk 1 ^ 20 * extract2 0 (psInv (fk 1) ^ 8)) = 24 * fk 1 ^ 4 * fk 2 ^ 8 := by
  have h8 : extract2 0 (psInv (fk 1) ^ 8) =
      extract2 0 (psInv (fk 1) ^ 4) ^ 2 + PowerSeries.X * extract2 1 (psInv (fk 1) ^ 4) ^ 2 := by
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_0]
  have hO8 : extract2 1 (psInv (fk 1) ^ 8) = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 := by
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_1,
      extract2_0_psInv_fk1_pow4, extract2_1_psInv_fk1_pow4]
    calc 2 * (fk 2 ^ 14 * psInv (fk 1) ^ 14 * psInv (fk 4) ^ 4) *
          (4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10)
        = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 * (psInv (fk 4) * fk 4) ^ 4 := by ring
      _ = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 := by rw [psInv_fk_mul 4]; ring
  have hre : fk 1 ^ 20 * extract2 0 (psInv (fk 1) ^ 8) =
      substPow 2 (fk 1 ^ 28 * psInv (fk 2) ^ 8) * psInv (fk 1) ^ 8 +
      PowerSeries.X * substPow 2 (16 * fk 1 ^ 4 * fk 2 ^ 8) := by
    rw [h8, extract2_0_psInv_fk1_pow4, extract2_1_psInv_fk1_pow4,
      substPow_mul (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_psInv_fk (by omega) (by omega),
      show (16 : PowerSeries ℤ) * fk 1 ^ 4 * fk 2 ^ 8 =
        ((16 : ℤ) : PowerSeries ℤ) * (fk 1 ^ 4 * fk 2 ^ 8) by simp; ring,
      substPow_int_mul (by omega), substPow_mul (by omega),
      substPow_pow (by omega), substPow_pow (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
    have h1 : fk 1 ^ 20 * (fk 2 ^ 14 * psInv (fk 1) ^ 14 * psInv (fk 4) ^ 4) ^ 2 =
        fk 2 ^ 28 * psInv (fk 4) ^ 8 * psInv (fk 1) ^ 8 := by
      calc fk 1 ^ 20 * (fk 2 ^ 14 * psInv (fk 1) ^ 14 * psInv (fk 4) ^ 4) ^ 2
          = fk 2 ^ 28 * psInv (fk 4) ^ 8 * psInv (fk 1) ^ 8 * (fk 1 * psInv (fk 1)) ^ 20 := by ring
        _ = fk 2 ^ 28 * psInv (fk 4) ^ 8 * psInv (fk 1) ^ 8 := by rw [fk_mul_inv 1]; ring
    have h2 : fk 1 ^ 20 * (PowerSeries.X * (4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10) ^ 2) =
        PowerSeries.X * (16 * fk 2 ^ 4 * fk 4 ^ 8) := by
      calc fk 1 ^ 20 * (PowerSeries.X * (4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10) ^ 2)
          = PowerSeries.X * (16 * fk 2 ^ 4 * fk 4 ^ 8) * (fk 1 * psInv (fk 1)) ^ 20 := by ring
        _ = PowerSeries.X * (16 * fk 2 ^ 4 * fk 4 ^ 8) := by rw [fk_mul_inv 1]; ring
    rw [mul_add, h1, h2]; simp; ring
  rw [hre, extract2_add, extract2_substPow2_mul (by omega), hO8,
    extract2_1_X_mul, extract2_0_substPow2]
  calc fk 1 ^ 28 * psInv (fk 2) ^ 8 * (8 * fk 2 ^ 16 * psInv (fk 1) ^ 24) + 16 * fk 1 ^ 4 * fk 2 ^ 8
      = 8 * fk 1 ^ 4 * fk 2 ^ 8 * (fk 1 * psInv (fk 1)) ^ 24 * (psInv (fk 2) * fk 2) ^ 8 +
        16 * fk 1 ^ 4 * fk 2 ^ 8 := by ring
    _ = 24 * fk 1 ^ 4 * fk 2 ^ 8 := by rw [fk_mul_inv 1, psInv_fk_mul 2]; ring

lemma extract2_0_fk1_pow4_W3_mod3 :
    psMod 3 (extract2 0 (fk 1 ^ 4 * (psi * substPow 3 psi) ^ 3)) (fk 1 ^ 4 * fk 2 ^ 8) := by
  let W := psi * substPow 3 psi
  have h1 : psMod 3 (fk 1 ^ 4 * W ^ 3) (substPow 2 (fk 1 ^ 8) * W ^ 2) := by
    have hm := psMod_mul_right (W ^ 2) fk1_pow4_W_mod3
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    have hL : fk 1 ^ 4 * W * W ^ 2 = fk 1 ^ 4 * W ^ 3 := by ring
    rw [hL] at hm; exact hm
  have h2 := extract2_psMod (r := 0) h1
  rw [extract2_substPow2_mul (by omega)] at h2
  refine psMod_trans h2 ?_
  have h3 := psMod_mul_left (fk 1 ^ 8) extract2_0_W_sq_mod3
  have hr : fk 1 ^ 8 * (fk 2 ^ 8 * psInv (fk 1) ^ 4) = fk 1 ^ 4 * fk 2 ^ 8 := by
    calc fk 1 ^ 8 * (fk 2 ^ 8 * psInv (fk 1) ^ 4)
        = fk 1 ^ 4 * fk 2 ^ 8 * (fk 1 * psInv (fk 1)) ^ 4 := by ring
      _ = fk 1 ^ 4 * fk 2 ^ 8 := by rw [fk_mul_inv 1]; ring
  rw [hr] at h3; exact h3

lemma extract2_0_fk1_pow20_Om8_W_mod3 :
    psMod 3 (extract2 0 (fk 1 ^ 20 * extract2 1 (psInv (fk 1) ^ 8) * (psi * substPow 3 psi)))
      (-fk 1 ^ 4 * fk 2 ^ 8) := by
  let W := psi * substPow 3 psi
  have hEm8_mod3 : psMod 3 (extract2 0 (psInv (fk 1) ^ 8)) (fk 2 ^ 8 * psInv (fk 1) ^ 20) := by
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_0]
    exact E0_sq_add_X_E1_sq_mod3
  have hO8 : extract2 1 (psInv (fk 1) ^ 8) = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 := by
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_1,
      extract2_0_psInv_fk1_pow4, extract2_1_psInv_fk1_pow4]
    calc 2 * (fk 2 ^ 14 * psInv (fk 1) ^ 14 * psInv (fk 4) ^ 4) *
          (4 * fk 2 ^ 2 * fk 4 ^ 4 * psInv (fk 1) ^ 10)
        = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 * (psInv (fk 4) * fk 4) ^ 4 := by ring
      _ = 8 * fk 2 ^ 16 * psInv (fk 1) ^ 24 := by rw [psInv_fk_mul 4]; ring
  have h1 : psMod 3 (fk 1 ^ 20 * extract2 1 (psInv (fk 1) ^ 8) * W)
      (substPow 2 (-fk 1 ^ 24) * psInv (fk 1) ^ 8) := by
    rw [hO8, substPow_neg (by omega), substPow_pow (by omega), substPow_fk (by omega) (by omega)]
    have hm := psMod_mul_left (fk 1 ^ 20 * (8 * fk 2 ^ 16 * psInv (fk 1) ^ 24)) W_mod3
    refine psMod_trans hm ?_
    have hsimp : fk 1 ^ 20 * (8 * fk 2 ^ 16 * psInv (fk 1) ^ 24) * (fk 2 ^ 8 * psInv (fk 1) ^ 4) =
        8 * fk 2 ^ 24 * psInv (fk 1) ^ 8 := by
      calc fk 1 ^ 20 * (8 * fk 2 ^ 16 * psInv (fk 1) ^ 24) * (fk 2 ^ 8 * psInv (fk 1) ^ 4)
          = 8 * fk 2 ^ 24 * psInv (fk 1) ^ 8 * (fk 1 * psInv (fk 1)) ^ 20 := by ring
        _ = 8 * fk 2 ^ 24 * psInv (fk 1) ^ 8 := by rw [fk_mul_inv 1]; ring
    rw [hsimp]
    intro d
    have hx : 8 * fk 2 ^ 24 * psInv (fk 1) ^ 8 - (-fk 2 ^ 24 * psInv (fk 1) ^ 8) =
        PowerSeries.C 3 * (3 * fk 2 ^ 24 * psInv (fk 1) ^ 8) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 3 _
  have h2 := extract2_psMod (r := 0) h1
  rw [extract2_substPow2_mul (by omega)] at h2
  refine psMod_trans h2 ?_
  have h3 := psMod_mul_left (-fk 1 ^ 24) hEm8_mod3
  have hr : -fk 1 ^ 24 * (fk 2 ^ 8 * psInv (fk 1) ^ 20) = -fk 1 ^ 4 * fk 2 ^ 8 := by
    calc -fk 1 ^ 24 * (fk 2 ^ 8 * psInv (fk 1) ^ 20)
        = -fk 1 ^ 4 * fk 2 ^ 8 * (fk 1 * psInv (fk 1)) ^ 20 := by ring
      _ = -fk 1 ^ 4 * fk 2 ^ 8 := by rw [fk_mul_inv 1]; ring
  rw [hr] at h3; exact h3

lemma extract2_1_T1_add_T2_mod9 :
    let S := borweinS
    let a := borweinA
    psMod 9 (extract2 1 (
      2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) +
      fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2))) 0 := by
  intro S a
  let W := psi * substPow 3 psi
  let S2 := substPow 2 S
  have hS : S = substPow 2 S2 + PowerSeries.X * substPow 2 W := by
    have h := ps_eq_substPow2_extract2 S
    rw [extract2_0_borweinS, extract2_1_borweinS] at h; exact h
  have hS2_1 : extract2 1 (S ^ 2) = 2 * S2 * W := by
    rw [extract2_sq_1, extract2_0_borweinS, extract2_1_borweinS]
  have hS3_1 : psMod 3 (extract2 1 (S ^ 3)) (PowerSeries.X * W ^ 3) := by
    rw [hS]
    have hc := psMod3_add_cube (substPow 2 S2) (PowerSeries.X * substPow 2 W)
    have hre : substPow 2 S2 ^ 3 + (PowerSeries.X * substPow 2 W) ^ 3 =
        substPow 2 (S2 ^ 3) + PowerSeries.X * substPow 2 (PowerSeries.X * W ^ 3) := by
      have h1 : substPow 2 (S2 ^ 3) = substPow 2 S2 ^ 3 := substPow_pow (by omega) S2 3
      have h2 : substPow 2 (PowerSeries.X * W ^ 3) = PowerSeries.X ^ 2 * substPow 2 W ^ 3 := by
        rw [substPow_mul (by omega), substPow_X (by omega), substPow_pow (by omega)]
      rw [h1, h2]; ring
    rw [hre] at hc
    have hex := extract2_psMod (r := 1) hc
    rw [extract2_add, extract2_1_substPow2, zero_add, extract2_1_X_mul, extract2_0_substPow2] at hex
    exact hex
  have hT1 : psMod 9 (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3))
      (fk 1 ^ 4 * W + 3 * fk 1 ^ 4 * (-S * W + S2 * W + PowerSeries.X * W ^ 3)) := by
    have hex_in : psMod 9 (extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3))
        (-4 * W + 6 * S2 * W - 3 * PowerSeries.X * W ^ 3) := by
      rw [extract2_sub, extract2_add,
        show (-4 : PowerSeries ℤ) * S = PowerSeries.C (-4) * S by simp, extract2_C_mul, extract2_1_borweinS,
        show (3 : PowerSeries ℤ) * S ^ 2 = PowerSeries.C 3 * S ^ 2 by simp, extract2_C_mul, hS2_1,
        show (3 : PowerSeries ℤ) * S ^ 3 = PowerSeries.C 3 * S ^ 3 by simp, extract2_C_mul]
      have h3 := psMod_int_mul_left 3 hS3_1
      rw [show (3 : ℤ) * 3 = 9 by norm_num] at h3
      have h3' : psMod 9 (PowerSeries.C 3 * extract2 1 (S ^ 3)) (PowerSeries.C 3 * (PowerSeries.X * W ^ 3)) := by
        simpa using h3
      have hsub := psMod_sub (psMod_refl 9 (PowerSeries.C (-4) * W + PowerSeries.C 3 * (2 * S2 * W))) h3'
      have hR : PowerSeries.C (-4) * W + PowerSeries.C 3 * (2 * S2 * W) -
          PowerSeries.C 3 * (PowerSeries.X * W ^ 3) =
          -4 * W + 6 * S2 * W - 3 * PowerSeries.X * W ^ 3 := by simp; ring
      rw [hR] at hsub; exact hsub
    have hm := psMod_mul (psMod_mul_left (2 * fk 1 ^ 4) psInv_borweinA_pow2_mod9) hex_in
    refine psMod_trans hm ?_
    intro d
    have hx : 2 * fk 1 ^ 4 * (1 - 3 * S) * (-4 * W + 6 * S2 * W - 3 * PowerSeries.X * W ^ 3) -
        (fk 1 ^ 4 * W + 3 * fk 1 ^ 4 * (-S * W + S2 * W + PowerSeries.X * W ^ 3)) =
        PowerSeries.C 9 * (fk 1 ^ 4 * (-W + 3 * S * W + S2 * W - 4 * S * S2 * W -
          PowerSeries.X * W ^ 3 + 2 * PowerSeries.X * S * W ^ 3)) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 9 _
  let Em8 := extract2 0 (psInv (fk 1) ^ 8)
  let Om8 := extract2 1 (psInv (fk 1) ^ 8)
  have hT2 : psMod 9 (fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2))
      (fk 1 ^ 20 * Em8 + 3 * fk 1 ^ 20 * (S * Em8 - S2 * Em8 - PowerSeries.X * Om8 * W)) := by
    have hex0 : psMod 9 (extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2))
        (Em8 - 3 * S2 * Em8 - 3 * PowerSeries.X * Om8 * W) := by
      have h1 := extract2_psMod (r := 0) (psMod_mul_left (psInv (fk 1) ^ 8) psInv_borweinA_pow2_mod9)
      have hrhs : extract2 0 (psInv (fk 1) ^ 8 * (1 - 3 * S)) =
          Em8 - 3 * S2 * Em8 - 3 * PowerSeries.X * Om8 * W := by
        rw [mul_sub, mul_one, extract2_sub,
          show psInv (fk 1) ^ 8 * (3 * S) = PowerSeries.C 3 * (psInv (fk 1) ^ 8 * S) by simp; ring,
          extract2_C_mul, extract2_mul_0, extract2_0_borweinS, extract2_1_borweinS]
        dsimp only [Em8, Om8, S2, W]; simp; ring
      rw [hrhs] at h1; exact h1
    have hm := psMod_mul (psMod_mul_left (fk 1 ^ 20) psInv_borweinA_pow10_mod9) hex0
    refine psMod_trans hm ?_
    intro d
    have hx : fk 1 ^ 20 * (1 + 3 * S) * (Em8 - 3 * S2 * Em8 - 3 * PowerSeries.X * Om8 * W) -
        (fk 1 ^ 20 * Em8 + 3 * fk 1 ^ 20 * (S * Em8 - S2 * Em8 - PowerSeries.X * Om8 * W)) =
        PowerSeries.C 9 * (fk 1 ^ 20 * (-S * S2 * Em8 - PowerSeries.X * S * Om8 * W)) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 9 _
  have hEm8_mod3 : psMod 3 Em8 (fk 2 ^ 8 * psInv (fk 1) ^ 20) := by
    dsimp only [Em8]
    rw [show psInv (fk 1) ^ 8 = (psInv (fk 1) ^ 4) ^ 2 by ring, extract2_sq_0]
    exact E0_sq_add_X_E1_sq_mod3
  have hf20_Em8_mod3 : psMod 3 (fk 1 ^ 20 * Em8) (fk 2 ^ 8) := by
    have h := psMod_mul_left (fk 1 ^ 20) hEm8_mod3
    have hr : fk 1 ^ 20 * (fk 2 ^ 8 * psInv (fk 1) ^ 20) = fk 2 ^ 8 := by
      calc fk 1 ^ 20 * (fk 2 ^ 8 * psInv (fk 1) ^ 20)
          = fk 2 ^ 8 * (fk 1 * psInv (fk 1)) ^ 20 := by ring
        _ = fk 2 ^ 8 := by rw [fk_mul_inv 1]; ring
    rw [hr] at h; exact h
  have hT12 : psMod 9
      (2 * fk 1 ^ 4 * psInv a ^ 2 * extract2 1 (-4 * S + 3 * S ^ 2 - 3 * S ^ 3) +
       fk 1 ^ 20 * psInv a ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv a ^ 2))
      ((fk 1 ^ 4 * W + fk 1 ^ 20 * Em8) +
       PowerSeries.C 3 * (PowerSeries.X * (fk 1 ^ 4 * W ^ 3 - fk 1 ^ 20 * Om8 * W))) := by
    refine psMod_trans (psMod_add hT1 hT2) ?_
    have hcancel3 : psMod 3 ((S - S2) * (fk 1 ^ 20 * Em8 - fk 1 ^ 4 * W)) 0 := by
      have hdiff : psMod 3 (fk 1 ^ 20 * Em8 - fk 1 ^ 4 * W) 0 := by
        simpa using psMod_sub hf20_Em8_mod3 fk1_pow4_W_mod3
      simpa [mul_zero] using psMod_mul_left (S - S2) hdiff
    have hcancel9 := psMod_int_mul_left 3 hcancel3
    rw [mul_zero, show (3 : ℤ) * 3 = 9 by norm_num] at hcancel9
    have hre : (fk 1 ^ 4 * W + 3 * fk 1 ^ 4 * (-S * W + S2 * W + PowerSeries.X * W ^ 3)) +
        (fk 1 ^ 20 * Em8 + 3 * fk 1 ^ 20 * (S * Em8 - S2 * Em8 - PowerSeries.X * Om8 * W)) =
        ((fk 1 ^ 4 * W + fk 1 ^ 20 * Em8) +
         PowerSeries.C 3 * (PowerSeries.X * (fk 1 ^ 4 * W ^ 3 - fk 1 ^ 20 * Om8 * W))) +
        ((3 : ℤ) : PowerSeries ℤ) * ((S - S2) * (fk 1 ^ 20 * Em8 - fk 1 ^ 4 * W)) := by simp; ring
    rw [hre]
    simpa [add_zero] using psMod_add (psMod_refl 9 _) hcancel9
  have hex := extract2_psMod (r := 1) hT12
  have hexR : extract2 1 ((fk 1 ^ 4 * W + fk 1 ^ 20 * Em8) +
      PowerSeries.C 3 * (PowerSeries.X * (fk 1 ^ 4 * W ^ 3 - fk 1 ^ 20 * Om8 * W))) =
      extract2 1 (fk 1 ^ 4 * W) + extract2 1 (fk 1 ^ 20 * Em8) +
      PowerSeries.C 3 * (extract2 0 (fk 1 ^ 4 * W ^ 3) - extract2 0 (fk 1 ^ 20 * Om8 * W)) := by
    rw [extract2_add, extract2_add, extract2_C_mul, extract2_1_X_mul, extract2_sub]
  rw [hexR] at hex
  have hB : psMod 9 (extract2 1 (fk 1 ^ 20 * Em8)) (-3 * fk 1 ^ 4 * fk 2 ^ 8) := by
    rw [extract2_1_fk1_pow20_Em8_exact]
    intro d
    have hx : 24 * fk 1 ^ 4 * fk 2 ^ 8 - (-3 * fk 1 ^ 4 * fk 2 ^ 8) =
        PowerSeries.C 9 * (3 * fk 1 ^ 4 * fk 2 ^ 8) := by simp; ring
    rw [← map_sub, hx, PowerSeries.coeff_C_mul]; exact dvd_mul_right 9 _
  have hCD9 := psMod_C_mul_left 3 (psMod_sub extract2_0_fk1_pow4_W3_mod3 extract2_0_fk1_pow20_Om8_W_mod3)
  rw [show (3 : ℤ) * 3 = 9 by norm_num] at hCD9
  have htot := psMod_add (psMod_add extract2_1_fk1_pow4_W_mod9 hB) hCD9
  refine psMod_trans hex (psMod_trans htot ?_)
  intro d
  have hx : -3 * fk 1 ^ 4 * fk 2 ^ 8 + -3 * fk 1 ^ 4 * fk 2 ^ 8 +
      PowerSeries.C 3 * (fk 1 ^ 4 * fk 2 ^ 8 - -fk 1 ^ 4 * fk 2 ^ 8) - 0 = 0 := by simp; ring
  rw [← map_sub, hx, map_zero]; exact dvd_zero 9

-- Main divisibility theorem: 243 ∣ (Akps 6).coeff (12 * n + 10)

theorem Akps6_12n_add_10_dvd_243 :
    ∀ n : ℕ, (243 : ℤ) ∣ (Akps 6).coeff (12 * n + 10) := by
  intro n
  have h81 : psMod 81 (extract2 1 (extract2 1 H560D)) 0 := by
    let Q := 2 * fk 1 ^ 4 * psInv borweinA ^ 2 * extract2 1 (-4 * borweinS + 3 * borweinS ^ 2 - 3 * borweinS ^ 3) +
        fk 1 ^ 20 * psInv borweinA ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv borweinA ^ 2) +
        6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) +
        3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)
    have h1 : psMod 81 (extract2 1 (extract2 1 H560D)) (PowerSeries.C 9 * extract2 1 Q) := by
      have h := extract2_psMod (r := 1) extract2_1_H560D_mod81
      have hC : (9 : PowerSeries ℤ) * Q = PowerSeries.C 9 * Q := by simp
      rw [show (9 : PowerSeries ℤ) * _ = PowerSeries.C 9 * Q from hC, extract2_C_mul] at h
      exact h
    have hinner : psMod 9 (extract2 1 Q) 0 := by
      have hre : Q =
          (2 * fk 1 ^ 4 * psInv borweinA ^ 2 * extract2 1 (-4 * borweinS + 3 * borweinS ^ 2 - 3 * borweinS ^ 3) +
           fk 1 ^ 20 * psInv borweinA ^ 10 * extract2 0 (psInv (fk 1) ^ 8 * psInv borweinA ^ 2)) +
          (6 * fk 1 ^ 12 * extract2 0 (fk 1 ^ 8) + 3 * fk 1 ^ 4 * extract2 0 (fk 1 ^ 24)) := by
        dsimp only [Q]; ring
      rw [hre, extract2_add]
      have h34 := extract2_psMod (r := 1) T3_add_T4_mod9
      rw [show extract2 1 (0 : PowerSeries ℤ) = 0 by ext d; rw [extract2_coeff]; simp] at h34
      simpa [add_zero] using psMod_add extract2_1_T1_add_T2_mod9 h34
    have h9 := psMod_int_mul_left 9 hinner
    rw [show ((9 : ℤ) : PowerSeries ℤ) = PowerSeries.C 9 by simp, mul_zero,
      show (9 : ℤ) * 9 = 81 by norm_num] at h9
    exact psMod_trans h1 h9
  have hd := h81 n
  rw [map_zero, sub_zero, extract2_coeff, extract2_coeff] at hd
  have hH : (extract3 1 (Akps 6)).coeff (2 * (2 * n + 1) + 1) =
      3 * H560D.coeff (2 * (2 * n + 1) + 1) := by
    rw [← three_mul_H560D, C_three_mul, PowerSeries.coeff_C_mul]
  have hAk : (Akps 6).coeff (12 * n + 10) = (extract3 1 (Akps 6)).coeff (2 * (2 * n + 1) + 1) := by
    rw [extract3_coeff, show 3 * (2 * (2 * n + 1) + 1) + 1 = 12 * n + 10 by omega]
  rw [hAk, hH]
  obtain ⟨q, hq⟩ := hd
  exact ⟨q, by linarith⟩

-- Part 2: Non-divisibility witness ¬ (729 : ℤ) ∣ (Akps 6).coeff 22 (fast O(N^2) List arithmetic)

def dotSum560D (a b : List ℤ) (d : ℕ) : ℕ → ℤ
  | 0 => a.getD 0 0 * b.getD d 0
  | k + 1 => dotSum560D a b d k + a.getD (k + 1) 0 * b.getD (d - (k + 1)) 0

lemma dotSum560D_eq_sum (a b : List ℤ) (d k : ℕ) :
    dotSum560D a b d k = ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (d - i) 0 := by
  induction k with
  | zero => simp [dotSum560D]
  | succ k ih => rw [dotSum560D, Finset.sum_range_succ, ih]

def stepList560D (r : ℕ) (l : List ℤ) : List ℤ :=
  List.ofFn (fun i : Fin 23 =>
    if r ≤ i.1 then l.getD i.1 0 - l.getD (i.1 - r) 0 else l.getD i.1 0)

def fkList560D (k : ℕ) : ℕ → List ℤ
  | 0 => List.ofFn (fun i : Fin 23 => if i.1 = 0 then (1 : ℤ) else 0)
  | N + 1 => stepList560D (k * (N + 1)) (fkList560D k N)

def mulList560D (a b : List ℤ) : List ℤ :=
  List.ofFn (fun d : Fin 23 => dotSum560D a b d.1 d.1)

lemma getD_ofFn_23 (f : Fin 23 → ℤ) {d : ℕ} (hd : d < 23) :
    (List.ofFn f).getD d 0 = f ⟨d, hd⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hd]

lemma fkTrunc_coeff_eq_fkList560D (k N : ℕ) :
    ∀ d < 23, (fkTrunc k N).coeff d = (fkList560D k N).getD d 0 := by
  induction N with
  | zero =>
    intro d hd
    unfold fkTrunc fkList560D
    rw [getD_ofFn_23 _ hd]
    simp [PowerSeries.coeff_one]
  | succ N ih =>
    intro d hd
    have hstep : fkTrunc k (N + 1) = fkTrunc k N * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k * (N + 1))) := by
      unfold fkTrunc
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp)]
      ring
    rw [hstep, mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    unfold fkList560D stepList560D
    rw [getD_ofFn_23 _ hd]
    split_ifs with hle
    · rw [ih d hd, ih (d - k * (N + 1)) (by omega)]
    · rw [sub_zero, ih d hd]

lemma coeff_mul_eq_mulList560D (p q : PowerSeries ℤ) (a b : List ℤ)
    (hp : ∀ i < 23, p.coeff i = a.getD i 0) (hq : ∀ i < 23, q.coeff i = b.getD i 0) :
    ∀ d < 23, (p * q).coeff d = (mulList560D a b).getD d 0 := by
  intro d hd
  unfold mulList560D
  rw [getD_ofFn_23 _ hd, dotSum560D_eq_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) d]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hp i (by omega), hq (d - i) (by omega)]

def a1List560D : List ℤ :=
  [1, 1, 3, 5, 10, 15, 28, 41, 69, 102, 160, 231, 352, 498, 732, 1027, 1470, 2031, 2856, 3896, 5382, 7272, 9896]

def a2List560D : List ℤ :=
  [1, 2, 7, 16, 39, 80, 171, 328, 638, 1168, 2133, 3744, 6540, 11092, 18687, 30816, 50421, 81136, 129582, 204160, 319340, 493952, 758781]

def a3List560D : List ℤ :=
  [1, 3, 12, 34, 96, 237, 576, 1296, 2856, 6005, 12360, 24624, 48148, 91851, 172368, 317268, 575592, 1027848, 1812316, 3153168, 5424864, 9226949, 15537744]

def denList560D : List ℤ :=
  mulList560D (mulList560D (fkList560D 1 22) (fkList560D 2 11)) (fkList560D 3 7)

lemma denList560D_eq_coeff : ∀ d < 23, (fk 1 * fk 2 * fk 3).coeff d = denList560D.getD d 0 := by
  have h1 : ∀ i < 23, (fk 1).coeff i = (fkList560D 1 22).getD i 0 := fun i hi => by
    rw [fk_coeff_eq_trunc (by omega) (by omega : i ≤ 22), fkTrunc_coeff_eq_fkList560D 1 22 i hi]
  have h2 : ∀ i < 23, (fk 2).coeff i = (fkList560D 2 11).getD i 0 := fun i hi => by
    have htr : (fk 2).coeff i = (fkTrunc 2 11).coeff i := by
      rw [fk_coeff_eq_trunc (by omega) (by omega : i ≤ 22)]
      have hsame : ∀ N ≥ 11, (fkTrunc 2 N).coeff i = (fkTrunc 2 11).coeff i := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          have hst : fkTrunc 2 (m + 1) = fkTrunc 2 m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1))) := by
            unfold fkTrunc
            rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp)]; ring
          rw [hst, coeff_mul_one_sub_X_pow _ (by omega : i < 2 * (m + 1)), ih]
      exact hsame 22 (by omega)
    rw [htr, fkTrunc_coeff_eq_fkList560D 2 11 i hi]
  have h3 : ∀ i < 23, (fk 3).coeff i = (fkList560D 3 7).getD i 0 := fun i hi => by
    have htr : (fk 3).coeff i = (fkTrunc 3 7).coeff i := by
      rw [fk_coeff_eq_trunc (by omega) (by omega : i ≤ 22)]
      have hsame : ∀ N ≥ 7, (fkTrunc 3 N).coeff i = (fkTrunc 3 7).coeff i := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => rfl
        | succ m hm ih =>
          have hst : fkTrunc 3 (m + 1) = fkTrunc 3 m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * (m + 1))) := by
            unfold fkTrunc
            rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp)]; ring
          rw [hst, coeff_mul_one_sub_X_pow _ (by omega : i < 3 * (m + 1)), ih]
      exact hsame 22 (by omega)
    rw [htr, fkTrunc_coeff_eq_fkList560D 3 7 i hi]
  have h12 := coeff_mul_eq_mulList560D (fk 1) (fk 2) _ _ h1 h2
  exact coeff_mul_eq_mulList560D (fk 1 * fk 2) (fk 3) _ _ h12 h3

lemma fk6_eq_fkList560D : ∀ d < 23, (fk 6).coeff d = (fkList560D 6 3).getD d 0 := by
  intro d hd
  have htr : (fk 6).coeff d = (fkTrunc 6 3).coeff d := by
    rw [fk_coeff_eq_trunc (by omega) (by omega : d ≤ 22)]
    have hsame : ∀ N ≥ 3, (fkTrunc 6 N).coeff d = (fkTrunc 6 3).coeff d := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        have hst : fkTrunc 6 (m + 1) = fkTrunc 6 m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (6 * (m + 1))) := by
          unfold fkTrunc
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
          rw [Finset.prod_insert (by simp)]; ring
        rw [hst, coeff_mul_one_sub_X_pow _ (by omega : d < 6 * (m + 1)), ih]
    exact hsame 22 (by omega)
  rw [htr, fkTrunc_coeff_eq_fkList560D 6 3 d hd]

lemma a1List560D_mul_denList560D : mulList560D a1List560D denList560D = fkList560D 6 3 := by
  decide

lemma A1ps_coeff_eq_a1List560D : ∀ d < 23, A1ps.coeff d = a1List560D.getD d 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have hmul : (A1ps * (fk 1 * fk 2 * fk 3)).coeff d = (fk 6).coeff d := by
      have h := congr_arg (PowerSeries.coeff d) A1ps_mul_fk
      simpa [mul_assoc] using h
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A1ps.coeff i * (fk 1 * fk 2 * fk 3).coeff j) d,
      fk6_eq_fkList560D d hd, ← a1List560D_mul_denList560D] at hmul
    unfold mulList560D at hmul
    rw [getD_ofFn_23 _ hd, dotSum560D_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ] at hmul
    have hrest : ∑ x ∈ Finset.range d, A1ps.coeff x * (fk 1 * fk 2 * fk 3).coeff (d - x) =
        ∑ x ∈ Finset.range d, a1List560D.getD x 0 * denList560D.getD (d - x) 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxd : x < d := Finset.mem_range.mp hx
      rw [ih x hxd (by omega), denList560D_eq_coeff (d - x) (by omega)]
    rw [hrest, Nat.sub_self, denList560D_eq_coeff 0 (by omega)] at hmul
    have hden0 : denList560D.getD 0 0 = 1 := by decide
    rw [hden0, mul_one, mul_one] at hmul
    linarith

lemma mul_a1_a1_eq : mulList560D a1List560D a1List560D = a2List560D := by decide
lemma mul_a2_a1_eq : mulList560D a2List560D a1List560D = a3List560D := by decide
lemma a3_dot_a3_22_mod : dotSum560D a3List560D a3List560D 22 22 % 729 = 486 := by decide

lemma Akps6_coeff_22_mod_729 : (Akps 6).coeff 22 % 729 = 486 := by
  have h2 : ∀ d < 23, (A1ps * A1ps).coeff d = a2List560D.getD d 0 := by
    intro d hd
    rw [coeff_mul_eq_mulList560D A1ps A1ps a1List560D a1List560D
      A1ps_coeff_eq_a1List560D A1ps_coeff_eq_a1List560D d hd, mul_a1_a1_eq]
  have h3 : ∀ d < 23, ((A1ps * A1ps) * A1ps).coeff d = a3List560D.getD d 0 := by
    intro d hd
    rw [coeff_mul_eq_mulList560D (A1ps * A1ps) A1ps a2List560D a1List560D
      h2 A1ps_coeff_eq_a1List560D d hd, mul_a2_a1_eq]
  have h6 := coeff_mul_eq_mulList560D ((A1ps * A1ps) * A1ps) ((A1ps * A1ps) * A1ps) a3List560D a3List560D h3 h3 22 (by omega)
  have hAk : Akps 6 = ((A1ps * A1ps) * A1ps) * ((A1ps * A1ps) * A1ps) := by
    rw [Akps_eq_pow 6]; ring
  rw [hAk, h6]
  unfold mulList560D
  rw [getD_ofFn_23 _ (by omega)]
  exact a3_dot_a3_22_mod

theorem Akps6_22_not_dvd_729 : ¬ (729 : ℤ) ∣ (Akps 6).coeff 22 := by
  intro ⟨q, hq⟩
  have h := Akps6_coeff_22_mod_729
  omega


theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n
    have h243 := Akps6_12n_add_10_dvd_243 n
    have hcoeff : (Akps 6).coeff (12 * n + 10) = (YaqubiMirzavaziri63.A 6 (12 * n + 10) : ℤ) := by
      unfold Akps YaqubiMirzavaziri63.A
      rw [PowerSeries.coeff_mk]
    rw [hcoeff] at h243
    exact_mod_cast (show ((3 ^ 5 : ℕ) : ℤ) ∣ (YaqubiMirzavaziri63.A 6 (12 * n + 10) : ℤ) by
      norm_num; exact h243)
  · refine ⟨1, ?_⟩
    intro h729
    have hnot := Akps6_22_not_dvd_729
    have hcoeff : (Akps 6).coeff 22 = (YaqubiMirzavaziri63.A 6 22 : ℤ) := by
      unfold Akps YaqubiMirzavaziri63.A
      rw [PowerSeries.coeff_mk]
    rw [hcoeff] at hnot
    have h729' : (729 : ℤ) ∣ (YaqubiMirzavaziri63.A 6 22 : ℤ) := by
      have : ((3 ^ 6 : ℕ) : ℤ) ∣ (YaqubiMirzavaziri63.A 6 22 : ℤ) := by exact_mod_cast h729
      simpa [show ((3 ^ 6 : ℕ) : ℤ) = 729 by norm_num] using this
    exact hnot h729'
