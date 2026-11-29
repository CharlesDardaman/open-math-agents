import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm
-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

-- A unitary perfect n has at most v_2(n) + 1 odd prime factors.
theorem card_odd_primeFactors_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 := by
  have hpos : 0 < n := h.2
  have h1 := prod_eq_two_mul h
  have hev : ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2), 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp1).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd : 2 ^ (n.primeFactors.filter (fun p => p ≠ 2)).card ∣ 2 * n := by
    rw [← h1, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hev).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hle
  omega


theorem factorization_three_eq_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : 3 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ z ∈ S, 128 ≤ z) : n.factorization 3 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hge : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
  by_contra hne
  have htwo : 2 ≤ n.factorization 3 := by omega
  have hsq : 3 ^ 2 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr htwo
  have hmem : 3 ∈ S := (hS 3).mpr ⟨Nat.prime_three, by decide, hsq⟩
  have : 128 ≤ 3 := hbig 3 hmem
  omega

theorem not_isUnitaryPerfect_three : ¬ Erdos1052.IsUnitaryPerfect 3 := by
  intro h
  have hsum := h.1
  have hset : Erdos1052.properUnitaryDivisors 3 = {1} := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdvd, _hc⟩
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd hdvd (by decide : ¬ 2 ∣ 3)
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, one_dvd 3, Nat.coprime_one_left 3⟩
  rw [hset, Finset.sum_singleton] at hsum
  omega

theorem padic_two_ge_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h4 : 4 ∣ padicValNat 2 n)
    (h3 : 3 ∣ n) (hv3 : n.factorization 3 = 1) : 4 ≤ padicValNat 2 n := by
  by_contra hlt
  have ha0 : padicValNat 2 n = 0 := by
    have : padicValNat 2 n < 4 := Nat.not_le.mp hlt
    omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3mem : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩, by decide⟩
  have hcard := card_odd_primeFactors_le hn
  have hone : (n.primeFactors.filter (fun p => p ≠ 2)).card = 1 := by
    have hle : (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ 1 := by
      rw [ha0] at hcard
      simpa using hcard
    have hge : 0 < (n.primeFactors.filter (fun p => p ≠ 2)).card := Finset.card_pos.mpr ⟨3, h3mem⟩
    omega
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
  have hp3 : p = 3 := by
    have hmem3 : 3 ∈ ({p} : Finset ℕ) := by simpa [hp] using h3mem
    have : 3 = p := by simpa using hmem3
    exact this.symm
  subst hp3
  have honly : n.primeFactors.filter (fun p => p ≠ 2) = {3} := hp
  have h2not : 2 ∉ n.primeFactors := by
    intro h2
    have : 1 ≤ n.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h2)
    rw [Nat.factorization_def n Nat.prime_two] at this
    omega
  have hfac : n.primeFactors = {3} := by
    ext q
    constructor
    · intro hq
      have hq2 : q ≠ 2 := by rintro rfl; exact h2not hq
      have : q ∈ n.primeFactors.filter (fun r => r ≠ 2) := Finset.mem_filter.mpr ⟨hq, hq2⟩
      simpa [honly] using this
    · intro hq
      simp only [Finset.mem_singleton] at hq
      subst hq
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have hn3 : n = 3 := by
    have hself := prod_primeFactors_pow_self hn0
    rw [hfac, Finset.prod_singleton, hv3, pow_one] at hself
    exact hself.symm
  exact not_isUnitaryPerfect_three (hn3 ▸ hn)

theorem abundancy_split {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 4 ≤ padicValNat 2 n) (hv3 : n.factorization 3 = 1) (h3 : 3 ∣ n) :
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    (24 / 17 : ℚ) ≤
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
    have : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]
      omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr this
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  let f : ℕ → ℚ := fun p => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  have hprod : ∏ p ∈ n.primeFactors, f p = 2 := by
    have hnum : ∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p) = 2 * n := by
      exact_mod_cast prod_eq_two_mul hn
    have hden : ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) = n := by
      exact_mod_cast prod_primeFactors_pow_self hn0
    have hterm : ∀ p ∈ n.primeFactors, f p =
        ((1 : ℚ) + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
      intro p hp
      have hp0 : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by
        have : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      unfold f
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp [hnQ]
  have h3e : 3 ∈ n.primeFactors.erase 2 := by
    rw [Finset.mem_erase]
    exact ⟨by decide, h3mem⟩
  have hsplit2 := Finset.mul_prod_erase n.primeFactors f h2mem
  have hsplit3 := Finset.mul_prod_erase (n.primeFactors.erase 2) f h3e
  have h2t : f 2 = 1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by
    unfold f
    rw [Nat.factorization_def n Nat.prime_two]
    push_cast
    rfl
  have h3t : f 3 = (4 / 3 : ℚ) := by
    unfold f
    rw [hv3]
    norm_num
  have hid : (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) = 2 := by
    have : f 2 * (f 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) = 2 := by
      rw [hsplit3, hsplit2, hprod]
    rw [h2t, h3t] at this
    calc
      (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) * (4 / 3 : ℚ) *
          (∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) =
          (1 + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
            ((4 / 3 : ℚ) * ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p) := by rw [mul_assoc]
      _ = 2 := this
  refine ⟨hid, ?_⟩
  set a : ℕ := padicValNat 2 n
  set P : ℚ := ∏ p ∈ (n.primeFactors.erase 2).erase 3, f p
  have hden_pos : (0 : ℚ) < 1 + ((2 : ℚ) ^ a)⁻¹ := by positivity
  have hden_ne : (1 + ((2 : ℚ) ^ a)⁻¹) * (4 / 3 : ℚ) ≠ 0 := by positivity
  have hPeq : P = 2 / ((1 + ((2 : ℚ) ^ a)⁻¹) * (4 / 3)) := by
    rw [eq_div_iff hden_ne, mul_comm]
    simpa [a, P, mul_assoc] using hid
  have hrewrite : 2 / ((1 + ((2 : ℚ) ^ a)⁻¹) * (4 / 3)) = (3 / 2 : ℚ) / (1 + ((2 : ℚ) ^ a)⁻¹) := by
    field_simp
    ring
  have hpow : (16 : ℚ) ≤ (2 : ℚ) ^ a := by
    have : (2 : ℚ) ^ 4 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    norm_num at this
    exact this
  have hinv : ((2 : ℚ) ^ a)⁻¹ ≤ (1 / 16 : ℚ) := by
    have : ((2 : ℚ) ^ a)⁻¹ ≤ (16 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hpow
    norm_num at this
    exact this
  have hden_le : 1 + ((2 : ℚ) ^ a)⁻¹ ≤ 17 / 16 := by linarith
  have hquot : (3 / 2 : ℚ) / (17 / 16) ≤ (3 / 2 : ℚ) / (1 + ((2 : ℚ) ^ a)⁻¹) :=
    div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  have hnum : (3 / 2 : ℚ) / (17 / 16) = 24 / 17 := by norm_num
  calc
    (24 / 17 : ℚ) = (3 / 2 : ℚ) / (17 / 16) := hnum.symm
    _ ≤ (3 / 2 : ℚ) / (1 + ((2 : ℚ) ^ a)⁻¹) := hquot
    _ = P := by rw [← hrewrite, hPeq]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R3.H1 := by
  intro n hn h4 h3 S hS hbig
  have hv3 := factorization_three_eq_one hn h3 S hS hbig
  have ha := padic_two_ge_four hn h4 h3 hv3
  have hsplit := abundancy_split hn ha hv3 h3
  exact ⟨ha, hv3, hsplit.1, hsplit.2⟩
