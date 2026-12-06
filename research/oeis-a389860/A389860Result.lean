import OMAReductions.R_oeis_a389860_R1_H1_R1_H1_R1_H2_R1
import OMAReductions.R_oeis_a389860_R1_H3_R2
import OMAReductions.R_oeis_a389860_R1_H2_R1
import OMAReductions.R_oeis_a389860_R1_H3_R2_H1_R1
import OMAReductions.R_oeis_a389860_R1_H1_R2
import OMAReductions.R_oeis_a389860_R1_H3_R2_H2_R1

namespace A389860

private theorem ratio_bounds {t : ℕ} (ht : 0 < t) (h4 : 4 ∣ t)
    (only : ∀ z : ℕ, 0 < z → z.totient = (2*t).totient → z = 2*t ∨ z = 3*t) :
    9626953600 ∣ (2*t).totient ∧ 10^202 < (2*t).totient := by
  have hq := OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H2_R1.exceptional_cofactor
    (d := 2) (Or.inl rfl) ht h4 only
  have hlarge := OMA.R_oeis_a389860_R1_H1_R1_H1_R1_H2_R1.exceptional_totient_lower
    (d := 2) (Or.inl rfl) ht h4 only
  have hp := Nat.totient_pos.mpr (Nat.mul_pos (by decide : 0 < 2) ht)
  have hdiv := Nat.totient_dvd_of_dvd (dvd_mul_left t 2)
  exact ⟨OMA.R_oeis_a389860_R1_H2_R1.ratio_pair_value h4 hq,
    lt_of_lt_of_le hlarge (Nat.le_of_dvd hp hdiv)⟩

/-- Necessary conditions on every counterexample to the three cases of A389860. -/
theorem residual_cases {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) :
    1296 ∣ k ∨ (n = 2 ∧ 9626953600 ∣ k ∧ 10^202 < k) := by
  have h16 := OMA.R_oeis_a389860_R1_H3_R2.integral_mean_forces_sixteen
    OMA.R_oeis_a389860_R1_H1_R1_H1_R1.odd_preimage_of_not_sixteen_dvd hn s hs hc hm
  by_cases h81 : 81 ∣ k
  · exact Or.inl ((by decide : Nat.Coprime 16 81).mul_dvd_of_dvd_of_dvd h16 h81)
  have hn2 : n = 2 := by
    rcases hn with h | h | h
    · exact (h81 (OMA.R_oeis_a389860_R1_H2_R1.integral_mean_forces_eighty_one (Or.inl h) s hs hc hm)).elim
    · exact h
    · exact (h81 (OMA.R_oeis_a389860_R1_H2_R1.integral_mean_forces_eighty_one (Or.inr h) s hs hc hm)).elim
  rw [hn2] at hc hm ⊢
  obtain ⟨t, ht, h4, _, hset⟩ :=
    OMA.R_oeis_a389860_R1_H2_R1.integral_pair_shape_of_not_eighty_one h81 s hs hc hm
  have he := ((hs (2*t)).mp (by simp [hset])).2
  have hclosed (z : ℕ) (hz : 0 < z) (hphi : z.totient = (2*t).totient) :
      z = 2*t ∨ z = 3*t := by
    simpa only [hset, Finset.mem_insert, Finset.mem_singleton] using (hs z).mpr ⟨hz, hphi.trans he⟩
  exact Or.inr ⟨rfl, he ▸ ratio_bounds ht h4 hclosed⟩

theorem no_integral_mean {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (bound : k ≤ 10^202) (h : ¬ 1296 ∣ k) (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = n) :
    ¬ n ∣ ∑ v ∈ s, v := by
  intro hm
  exact (Nat.not_lt_of_ge bound) ((residual_cases hn s hs hc hm).resolve_left h).2.2

/-- In the range k ≤ 10^202, or away from multiples of 2^39, an
integral-mean counterexample has exactly three preimages and 1296 divides k. -/
theorem bounded_cardinality {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (outside : k ≤ 10^202 ∨ ¬ 2^39 ∣ k)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) : n = 3 ∧ 1296 ∣ k := by
  have three : n = 3 := by
    rcases hn with h | h | h
    · obtain ⟨hd,hl⟩ := OMA.R_oeis_a389860_R1_H1_R2.one_two_integral_bound (Or.inl h) s hs hc hm
      exact (outside.elim (fun b => (Nat.not_lt_of_ge b) hl) (fun b => b hd)).elim
    · obtain ⟨hd,hl⟩ := OMA.R_oeis_a389860_R1_H1_R2.one_two_integral_bound (Or.inr h) s hs hc hm
      exact (outside.elim (fun b => (Nat.not_lt_of_ge b) hl) (fun b => b hd)).elim
    · exact h
  exact ⟨three,(residual_cases hn s hs hc hm).resolve_right (fun h => by omega)⟩

/-- A mixed-parity triple of integral mean has its third member in one
residue class modulo 216 throughout the stated range. -/
theorem bounded_mixed_triple {k x : ℕ} (outside : k ≤ 2*10^202 ∨ ¬ 2^21 ∣ k)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = 3) (hx : x ∈ s) (ho : Odd x) (mean : 3 ∣ ∑ v ∈ s, v) :
    ∃ y : ℕ, y % 216 = 108 ∧ s = {x,2*x,y} := by
  have out40 : k ≤ 2*10^202 ∨ ¬ 2^40 ∣ k :=
    outside.imp id (fun h h40 => h ((by decide : 2^21 ∣ 2^40).trans h40))
  obtain ⟨y,hy,shape⟩ := OMA.R_oeis_a389860_R1_H1_R2.three_with_odd out40 s hs hc hx ho
  have h27 : 27 ∣ y := by
    by_contra h
    obtain ⟨hd,hl⟩ := OMA.R_oeis_a389860_R1_H3_R2_H2_R1.mixed_three_bound s hs ho shape hy h mean
    exact outside.elim (fun b => (Nat.not_lt_of_ge b) hl) (fun b => b ((dvd_mul_right (2^21) (3^14)).trans hd))
  exact ⟨y,by omega,shape⟩

/-- The two remaining forms of a counterexample throughout the bounded range. -/
theorem bounded_counterexample {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (outside : k ≤ 10^202 ∨ ¬ 2^21 ∣ k)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) :
    n = 3 ∧ 1296 ∣ k ∧ ((∀ v ∈ s, 36 ∣ v) ∨
      ∃ x y : ℕ, Odd x ∧ y % 216 = 108 ∧ s = {x,2*x,y}) := by
  have out39 : k ≤ 10^202 ∨ ¬ 2^39 ∣ k :=
    outside.imp id (fun h h39 => h ((by decide : 2^21 ∣ 2^39).trans h39))
  obtain ⟨rfl,hd⟩ := bounded_cardinality hn out39 s hs hc hm
  refine ⟨rfl,hd,?_⟩
  obtain ⟨_,hall | ⟨x,y,ho,_,_,_,_,shape⟩⟩ := OMA.R_oeis_a389860_R1.integral_mean_cases hn s hs hc hm
  · have nine := OMA.R_oeis_a389860_R1_H2_R1.all_nine hs hall (Or.inr hc) (fun _ => hm)
    exact Or.inl (fun v hv => (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd (hall v hv) (nine v hv))
  · have out21 : k ≤ 2*10^202 ∨ ¬ 2^21 ∣ k := outside.imp (fun h => by omega) id
    obtain ⟨z,hz,hsz⟩ := bounded_mixed_triple out21 s hs hc (by simp [shape] : x ∈ s) ho hm
    exact Or.inr ⟨x,z,ho,hz,hsz⟩

private lemma scale_prime_power {p x : ℕ} (hp : p.Prime) (hx : p ∣ x) (a : ℕ) :
    (p^a*x).totient = p^a*x.totient := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hx _),
      ih, mul_assoc]

private lemma scale_if {p x a : ℕ} (hp : p.Prime) (h : p ∣ x ∨ a = 0) :
    (p^a*x).totient = p^a*x.totient := by
  rcases h with hx | rfl
  · exact scale_prime_power hp hx a
  · simp

/-- Multiplying each seed by the same integer preserves distinctness. Each
new prime p contributes (p-1)*p^c to the totient, and the factors already
present in the seed contribute their full powers. -/
private lemma scaled_four {p q mask u v c base : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (seeds s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = base*p^c)
    (h2 : 2 ∣ mask ∨ u = 0) (h3 : 3 ∣ mask ∨ v = 0)
    (he : (p-1)*q*2^u*3^v = base) (hc : seeds.card = 4)
    (cert : ∀ z ∈ seeds, 0 < z ∧ mask ∣ z ∧ ¬ p ∣ z ∧ z.totient = q) :
    4 ≤ s.card := by
  let m := p^(c+1)*(2^u*3^v)
  have hpos : 0 < p := hp.pos
  have hm : 0 < m := by dsimp [m]; positivity
  have hinj : Function.Injective (fun z : ℕ => m*z) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have cp2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  have cp3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp3)
  have incl : seeds.image (fun z => m*z) ⊆ s := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hzpos, hmask, hcop, hphi⟩ := cert z hz
    have cop := (((cp2.pow_right u).mul_right (cp3.pow_right v)).mul_right
      (hp.coprime_iff_not_dvd.mpr hcop)).pow_left (c+1)
    apply (hs _).mpr
    refine ⟨Nat.mul_pos hm hzpos, ?_⟩
    dsimp [m]
    rw [Nat.mul_assoc, Nat.totient_mul cop, Nat.totient_prime_pow_succ hp,
      Nat.mul_assoc (2^u) (3^v) z,
      scale_if Nat.prime_two (h2.imp_left (fun h => dvd_mul_of_dvd_right (h.trans hmask) (3^v))),
      scale_if Nat.prime_three (h3.imp_left (fun h => h.trans hmask)), hphi, ← he]
    ring
  exact (Finset.card_image_of_injective seeds hinj).trans hc ▸ Finset.card_le_card incl

set_option maxRecDepth 8192 in
private lemma prime_data {p : ℕ} (h : p ∈ ({5,7,13,19,37,109,163} : Finset ℕ)) :
    p.Prime ∧ 3 < p ∧ ¬ 11 ∣ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem four_at_selected_prime {p : ℕ} (h : p ∈ ({5,7,13,19,37,109,163} : Finset ℕ))
    (a b c : ℕ) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = 1296*2^a*3^b*p^c) : 4 ≤ s.card := by
  have facts := prime_data h
  have lift (q mask u v : ℕ) (seeds : Finset ℕ) := @scaled_four p q mask u v c
    (1296*2^a*3^b) facts.1 facts.2.1 seeds s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lift 324 6 a b {972,978,1026,1134} (Or.inl (by decide)) (Or.inl (by decide))
      (by norm_num [pow_succ]) (by decide) (by decide)
  · exact lift 216 6 a b {648,654,666,684} (Or.inl (by decide)) (Or.inl (by decide))
      (by norm_num [pow_succ]) (by decide) (by decide)
  · cases b with
    | zero =>
      exact lift 108 2 a 0 {218,266,324,342} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num [pow_succ]) (by decide) (by decide)
    | succ b =>
      exact lift 324 6 a b {972,978,1026,1134} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
  · exact lift 72 6 a b {216,222,234,252} (Or.inl (by decide)) (Or.inl (by decide))
      (by norm_num [pow_succ]) (by decide) (by decide)
  · cases a with
    | zero =>
      exact lift 36 3 0 b {57,63,108,114} (Or.inr rfl) (Or.inl (by decide))
        (by norm_num [pow_succ]) (by decide) (by decide)
    | succ a =>
      exact lift 72 6 a b {216,228,234,252} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
  · rcases b with _ | (_ | (_ | b))
    · exact lift 12 2 a 0 {26,28,36,42} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num [pow_succ]) (by decide) (by decide)
    · exact lift 36 2 a 0 {74,76,108,114} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
    · exact lift 108 2 a 0 {266,324,342,378} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
    · exact lift 324 6 a b {972,978,1026,1134} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
  · cases b with
    | zero =>
      exact lift 8 2 a 0 {16,20,24,30} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num [pow_succ]) (by decide) (by decide)
    | succ b =>
      exact lift 24 6 a b {72,78,84,90} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)

/-- All three A389860 assertions hold on these seven unbounded families. -/
theorem selected_prime_values {p : ℕ} (h : p ∈ ({5,7,13,19,37,109,163} : Finset ℕ))
    (a b c : ℕ) {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = 2^a*3^b*p^c)
    (hc : s.card = n) : ¬ n ∣ ∑ z ∈ s, z := by
  obtain ⟨hp, hp3, h11p⟩ := prime_data h
  have cp2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  have cp3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp3)
  intro hm
  rcases residual_cases hn s hs hc hm with hdiv | ⟨_, hd, _⟩
  · have h16 := (by decide : 16 ∣ 1296).trans hdiv
    have h81 := (by decide : 81 ∣ 1296).trans hdiv
    have c16p : Nat.Coprime 16 p := cp2.symm.pow_left 4
    have c81p : Nat.Coprime 81 p := cp3.symm.pow_left 4
    have h16a := ((by decide : Nat.Coprime 16 3).pow_right b).dvd_of_dvd_mul_right
      ((c16p.pow_right c).dvd_of_dvd_mul_right h16)
    have h81b := ((by decide : Nat.Coprime 81 2).pow_right a).dvd_of_dvd_mul_left
      ((c81p.pow_right c).dvd_of_dvd_mul_right h81)
    have ha : 4 ≤ a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp h16a
    have hb : 4 ≤ b := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp h81b
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
    have hval : 2^(4+r)*3^(4+t)*p^c = 1296*2^r*3^t*p^c := by rw [pow_add, pow_add]; ring
    rw [hval] at hs
    have := four_at_selected_prime h r t c s hs
    omega
  · have q : Nat.Prime 11 := by decide
    exact (q.not_dvd_mul (q.not_dvd_mul
      (fun w => (by decide : ¬ 11 ∣ 2) (q.dvd_of_dvd_pow w))
      (fun w => (by decide : ¬ 11 ∣ 3) (q.dvd_of_dvd_pow w)))
      (fun w => h11p (q.dvd_of_dvd_pow w))) ((by decide : 11 ∣ 9626953600).trans hd)

set_option maxRecDepth 8192 in
/-- Four roots survive multiplication by any common factor coprime to
2*3*5*7*13, since the seeds 72, 78, 84, 90 all have totient 24. -/
theorem four_at_coprime_totient {m : ℕ} (hm : 0 < m) (hc : m.Coprime 2730)
    (a b : ℕ) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = 24*2^a*3^b*m.totient) : 4 ≤ s.card := by
  let seeds : Finset ℕ := {72,78,84,90}
  let f := m*(2^a*3^b)
  have hf : 0 < f := by dsimp [f]; positivity
  have inj : Function.Injective (fun z : ℕ => f*z) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hf e
  have cert : ∀ z ∈ seeds, 0 < z ∧ 2 ∣ z ∧ 3 ∣ z ∧ z ∣ 2730^3 ∧ z.totient = 24 := by decide
  have h2 := hc.coprime_dvd_right (by decide : 2 ∣ 2730)
  have h3 := hc.coprime_dvd_right (by decide : 3 ∣ 2730)
  have incl : seeds.image (fun z => f*z) ⊆ s := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hzpos, hz2, hz3, hdiv, hphi⟩ := cert z hz
    have cop := ((h2.pow_right a).mul_right (h3.pow_right b)).mul_right
      ((hc.pow_right 3).coprime_dvd_right hdiv)
    apply (hs _).mpr
    refine ⟨Nat.mul_pos hf hzpos, ?_⟩
    dsimp [f]
    rw [Nat.mul_assoc, Nat.totient_mul cop, Nat.mul_assoc (2^a) (3^b) z,
      scale_prime_power Nat.prime_two (dvd_mul_of_dvd_right hz2 (3^b)) a,
      scale_prime_power Nat.prime_three hz3 b, hphi]
    ring
  exact (Finset.card_image_of_injective seeds inj).trans (by decide : seeds.card = 4) ▸
    Finset.card_le_card incl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- For every prime p > 3, all of these totient values have at least four
positive preimages, including the small primes dividing 2730. -/
theorem four_at_arbitrary_prime {p : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (a b c : ℕ) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = 24*2^a*3^b*((p-1)*p^c)) : 4 ≤ s.card := by
  by_cases hcop : p.Coprime 2730
  · apply four_at_coprime_totient (pow_pos hp.pos (c+1)) (hcop.pow_left (c+1)) a b s
    simpa only [Nat.totient_prime_pow_succ hp, Nat.mul_comm (p^c) (p-1)] using hs
  have hdiv : p ∣ 2730 := by by_contra hn; exact hcop (hp.coprime_iff_not_dvd.mpr hn)
  rw [show 2730 = 2*3*5*7*13 by decide] at hdiv
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)] at hdiv
  have small : p = 5 ∨ p = 7 ∨ p = 13 := by omega
  let base := (p-1)*24*2^a*3^b
  have hvalue : 24*2^a*3^b*((p-1)*p^c) = base*p^c := by dsimp [base]; ring
  rw [hvalue] at hs
  have lift (q mask u v : ℕ) (seeds : Finset ℕ) := @scaled_four p q mask u v c
    base hp hgt seeds s hs
  dsimp [base] at lift
  rcases small with rfl | rfl | rfl
  · cases b with
    | zero =>
      exact lift 24 2 a 0 {52,56,72,78} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num) (by decide) (by decide)
    | succ b =>
      exact lift 72 6 a b {216,222,228,234} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
  · cases b with
    | zero =>
      exact lift 24 2 a 0 {52,72,78,90} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num) (by decide) (by decide)
    | succ b =>
      exact lift 72 6 a b {216,222,228,234} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)
  · cases b with
    | zero =>
      exact lift 24 2 a 0 {56,70,72,84} (Or.inl (by decide)) (Or.inr rfl)
        (by norm_num) (by decide) (by decide)
    | succ b =>
      exact lift 72 6 a b {216,222,228,252} (Or.inl (by decide)) (Or.inl (by decide))
        (by norm_num [pow_succ]; ring) (by decide) (by decide)

/-- A singleton below the certified ratio bound has exact 2-adic order two,
four forced prime squares, and a further condition at 13 or 19. -/
theorem singleton_below_bound {a : ℕ} (ha : 0 < a) (bound : a.totient ≤ 10^202)
    (unique : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a) :
    ¬ 8 ∣ a ∧ 1806^2 ∣ a ∧ ((27 ∣ a ∧ 361 ∣ a) ∨ (¬ 27 ∣ a ∧ 13 ∣ a)) := by
  have h4 : 4 ∣ a := by
    by_contra h
    rcases Nat.even_or_odd a with ⟨u, hu⟩ | ho
    · have he : a = 2*u := by omega
      have hod : Odd u := Nat.odd_iff.mpr (by omega)
      have heq : u.totient = a.totient := by
        rw [he, Nat.totient_mul hod.coprime_two_left, Nat.totient_two, one_mul]
      have := unique u (by omega) heq
      omega
    · have heq : (2*a).totient = a.totient := by
        rw [Nat.totient_mul ho.coprime_two_left, Nat.totient_two, one_mul]
      have := unique (2*a) (by omega) heq
      omega
  have h8 : ¬ 8 ∣ a := by
    rintro ⟨t, ht⟩
    have he : a = 2*(4*t) := by omega
    have hpos : 0 < 4*t := by omega
    have only (z : ℕ) (hz : 0 < z) (e : z.totient = (2*(4*t)).totient) :
        z = 2*(4*t) ∨ z = 3*(4*t) :=
      Or.inl ((unique z hz (by simpa only [he] using e)).trans he)
    have hlarge := (ratio_bounds hpos (dvd_mul_right 4 t) only).2
    rw [← he] at hlarge
    exact (Nat.not_lt_of_ge bound) hlarge
  have hb := OMA.R_oeis_a389860_R1_H3_R2_H1_R1.basic_squares ha h4 unique
  exact ⟨h8, hb, OMA.R_oeis_a389860_R1_H3_R2_H1_R1.odd_part_alternatives ha
    ((by decide : 36 ∣ 1806^2).trans hb) h8 unique⟩

/-- Every prime searched by inversion has p−1 dividing the given totient. -/
theorem candidate_prime_divisor {p x : ℕ} (hp : p.Prime) (hx : p ∣ x) :
    p-1 ∣ x.totient := by
  simpa only [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hx

/-- The two disjoint ways to obtain an even preimage at level 2k. -/
theorem even_preimage_step {k x : ℕ} :
    (0 < x ∧ Even x ∧ x.totient = 2*k) ↔
      ∃ u : ℕ, 0 < u ∧ x = 2*u ∧
        ((Odd u ∧ u.totient = 2*k) ∨ (Even u ∧ u.totient = k)) := by
  constructor
  · rintro ⟨hx, ⟨u, hu⟩, he⟩
    have hx2 : x = 2*u := by omega
    refine ⟨u, by omega, hx2, ?_⟩
    rw [hx2] at he
    rcases Nat.even_or_odd u with even | odd
    · right
      have eqphi := Nat.totient_mul_of_prime_of_dvd Nat.prime_two (even.two_dvd)
      exact ⟨even, by omega⟩
    · left
      rw [Nat.totient_mul odd.coprime_two_left, Nat.totient_two, one_mul] at he
      exact ⟨odd, he⟩
  · rintro ⟨u, hu, rfl, ho | he⟩
    · exact ⟨by omega, ⟨u, by omega⟩, by
        rw [Nat.totient_mul ho.1.coprime_two_left, Nat.totient_two, one_mul, ho.2]⟩
    · exact ⟨by omega, ⟨u, by omega⟩, by
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two he.1.two_dvd, he.2]⟩

end A389860

#print axioms A389860.residual_cases
#print axioms A389860.no_integral_mean
#print axioms A389860.selected_prime_values
#print axioms A389860.four_at_coprime_totient
#print axioms A389860.four_at_arbitrary_prime
#print axioms A389860.singleton_below_bound
#print axioms A389860.candidate_prime_divisor
#print axioms A389860.even_preimage_step

#print axioms A389860.bounded_cardinality
#print axioms A389860.bounded_mixed_triple

#print axioms A389860.bounded_counterexample
