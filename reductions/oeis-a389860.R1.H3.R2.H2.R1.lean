import OMAReductions.R_oeis_a389860_R1_H3_R2

/-!
Suppose the preimages of φ(w) are w and 2w, with w odd and divisible by
nine but not by 27. A unique odd preimage at twice that totient forces
two explicit chains of prime squares, according to whether 13 divides w.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H3_R2_H2_R1

private lemma scale {a t : ℕ} (ha : 0 < a) (ht : a ∣ t) :
    (a*t).totient = a*t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul a t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ha)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

private lemma coefficient {w u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) :
    ∃ v : ℕ, Odd v ∧ v ∣ w ∧ w.totient = (6*u)*v.totient := by
  have both := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h9 hu
  obtain ⟨s,hs⟩ := both
  have eq : w = 9*(u*(u*s)) := hs.trans (by ring)
  have pos := hw.pos
  have hu0 : 0 < u := by
    by_contra hn
    have hz : u = 0 := by omega
    simp only [hz,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  have e : w = (9*u)*(u*s) := eq.trans (by ring)
  have h3 : ¬ 3 ∣ u*(u*s) := by rw [eq] at h27; omega
  refine ⟨u*s,(Nat.odd_mul.mp (e ▸ hw)).2,⟨9*u,e.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2),
    show Nat.totient 9 = 6 by decide, scale hu0 (dvd_mul_right u s)]
  ring

/-- A second multiple of four at the upper value would yield a second
even member in the lower fibre. -/
private lemma isolated {w z : ℕ} (hw : Odd w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hz : 0 < z) (he : (4*z).totient = (4*w).totient) : z = w := by
  have double (t : ℕ) : (4*t).totient = 2*(2*t).totient := by
    rw [show 4*t = 2*(2*t) by omega, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 t)]
  rw [double z,double w,Nat.totient_two_mul_of_odd hw] at he
  have h := pair (2*z) (by omega) (by omega)
  have := Nat.odd_iff.mp hw
  omega

/-- For the primes used here, a prime present in w must occur squared.
Otherwise replacing it by its predecessor produces an additional multiple of four. -/
private lemma present_square {w c u : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hc : c = 6 ∨ c = 12) (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u)
    (hp : (c*u+1).Prime) (mem : c*u+1 ∣ w) : (c*u+1)^2 ∣ w := by
  let d := c*u
  have hd := hp.two_le
  have hd0 : 0 < d := by dsimp [d]; omega
  have hodd : Odd (d+1) := by
    have h2 : 2 ∣ d := dvd_mul_of_dvd_left (by omega : 2 ∣ c) u
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨r,hr⟩ := mem
  have pos := hw.pos
  have hr0 := Nat.pos_of_mul_pos_left (hr ▸ pos)
  by_contra hn
  have hnot : ¬ d+1 ∣ 4*r := by
    have hcop : (d+1).Coprime 4 := hodd.coprime_two_right.pow_right 2
    intro h
    exact hn (hr ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d+1) (hcop.dvd_of_dvd_mul_left h)))
  have both := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h9 hu
  have h9u : 9*u ∣ w := (Nat.mul_dvd_mul_left 9 (dvd_pow_self u (by decide : 2 ≠ 0))).trans both
  have h36 : 36*u ∣ 4*w := by simpa only [← Nat.mul_assoc] using Nat.mul_dvd_mul_left 4 h9u
  have eq : 4*w = (d+1)*(4*r) := by rw [hr]; ring
  have ht : d ∣ 4*r := by
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)).dvd_of_dvd_mul_left
    rw [← eq]
    exact (Nat.mul_dvd_mul_right (by rcases hc with rfl | rfl <;> decide : c ∣ 36) u).trans h36
  have alt : (4*(d*r)).totient = (4*w).totient := by
    rw [show 4*(d*r) = d*(4*r) by ring,eq,scale hd0 ht,
      Nat.totient_mul_of_prime_of_not_dvd hp hnot,Nat.add_one_sub_one]
  have e := isolated hw pair (Nat.mul_pos hd0 hr0) alt
  have eqr : w = (d+1)*r := hr
  have lt : d*r < w := by rw [eqr,Nat.add_mul,Nat.one_mul]; omega
  exact (Nat.ne_of_lt lt) e

private lemma lower_square {w u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) (hp : (6*u+1).Prime) : (6*u+1)^2 ∣ w := by
  apply present_square hw h9 pair (Or.inl rfl) hu cop hp
  by_contra miss
  obtain ⟨v,hv,hvw,he⟩ := coefficient hw h9 h27 hu cop
  have hpv : ¬ 6*u+1 ∣ v := fun h => miss (h.trans hvw)
  have odd : Odd (6*u+1) := ⟨3*u,by omega⟩
  have prododd := odd.mul hv
  have h := pair ((6*u+1)*v) prododd.pos (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpv,Nat.add_one_sub_one,he])
  rcases h with eq | eq
  · exact miss (eq ▸ dvd_mul_right (6*u+1) v)
  · exact prododd.not_two_dvd_nat (eq ▸ dvd_mul_right 2 w)

/-- When 13 is missing, every odd preimage at the doubled value contains
13 if that odd preimage is unique. -/
private lemma thirteen_in_upper {w x : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (miss : ¬ 13 ∣ w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) : 13 ∣ x := by
  obtain ⟨v,hv,hvw,he⟩ := coefficient (u := 1) hw h9 h27 (by simp) (by decide)
  have hn : ¬ 13 ∣ v := fun h => miss (h.trans hvw)
  have e := only (13*v) ((by decide : Odd 13).mul hv) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) hn,he]
    omega)
  exact e ▸ dvd_mul_right 13 v

private lemma upper_square {w x u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x)
    (miss : ¬ 13 ∣ w) (hit : 13 ∣ x)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) (away : 12*u+1 ≠ 13)
    (hp : (12*u+1).Prime) : (12*u+1)^2 ∣ w := by
  apply present_square hw h9 pair (Or.inr rfl) hu cop hp
  by_contra hn
  obtain ⟨v,hv,hvw,he⟩ := coefficient hw h9 h27 hu cop
  have hqv : ¬ 12*u+1 ∣ v := fun h => hn (h.trans hvw)
  have odd : Odd (12*u+1) := ⟨6*u,by omega⟩
  have e := only ((12*u+1)*v) (odd.mul hv) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hqv,Nat.add_one_sub_one,he]
    ring)
  have h13 : (13 : ℕ).Prime := by decide
  have hnq : ¬ 13 ∣ 12*u+1 := fun h => away ((Nat.prime_dvd_prime_iff_eq h13 hp).mp h).symm
  exact (h13.not_dvd_mul hnq (fun h => miss (h.trans hvw))) (e ▸ hit)

private lemma record_square {a m f p : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = f)
    (hp : p.Prime) (hc : m.Coprime p) (hs : p^2 ∣ a) :
    (m*p)^2 ∣ a ∧ ((m*p)^2).totient = f*(p*(p-1)) := by
  have hc2 := (hc.pow_left 2).pow_right 2
  rw [mul_pow, Nat.totient_mul hc2, Nat.totient_prime_pow_succ hp 1, pow_one, h.2]
  exact ⟨hc2.mul_dvd_of_dvd_of_dvd h.1 hs, rfl⟩

private lemma cert_124027567 : Nat.Prime 124027567 := by
  apply lucas_primality _ (10 : ZMod 124027567) (by reduce_mod_char)
  intro r hr h
  rw [show 124027567-1 = 2*(3*(13*(43*(36979)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 36979)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_141569107 : Nat.Prime 141569107 := by
  apply lucas_primality _ (3 : ZMod 141569107) (by reduce_mod_char)
  intro r hr h
  rw [show 141569107-1 = 2*(3*(7*(79*(42667)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 79),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 42667)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_141588763 : Nat.Prime 141588763 := by
  apply lucas_primality _ (2 : ZMod 141588763) (by reduce_mod_char)
  intro r hr h
  rw [show 141588763-1 = 2*(3*(7*(547*(6163)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 547),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6163)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_262218037 : Nat.Prime 262218037 := by
  apply lucas_primality _ (2 : ZMod 262218037) (by reduce_mod_char)
  intro r hr h
  rw [show 262218037-1 = 2*(2*(3*(21851503))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_11275375549 : Nat.Prime 11275375549 := by
  apply lucas_primality _ (6 : ZMod 11275375549) (by reduce_mod_char)
  intro r hr h
  rw [show 11275375549-1 = 2*(2*(3*(43*(21851503)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_13158242509 : Nat.Prime 13158242509 := by
  apply lucas_primality _ (10 : ZMod 13158242509) (by reduce_mod_char)
  intro r hr h
  rw [show 13158242509-1 = 2*(2*(3*(3613*(303493)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 303493)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_2909046891643 : Nat.Prime 2909046891643 := by
  apply lucas_primality _ (7 : ZMod 2909046891643) (by reduce_mod_char)
  intro r hr h
  rw [show 2909046891643-1 = 2*(3*(43*(11275375549))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr cert_11275375549] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_17454281349859 : Nat.Prime 17454281349859 := by
  apply lucas_primality _ (10 : ZMod 17454281349859) (by reduce_mod_char)
  intro r hr h
  rw [show 17454281349859-1 = 2*(3*(2909046891643)) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr cert_2909046891643] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_20368965927463 : Nat.Prime 20368965927463 := by
  apply lucas_primality _ (3 : ZMod 20368965927463) (by reduce_mod_char)
  intro r hr h
  rw [show 20368965927463-1 = 2*(3*(43*(3613*(21851503)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_23763792494527 : Nat.Prime 23763792494527 := by
  apply lucas_primality _ (10 : ZMod 23763792494527) (by reduce_mod_char)
  intro r hr h
  rw [show 23763792494527-1 = 2*(3*(7*(43*(3613*(3641917))))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3641917)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma finish {w m f : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (h : m^2 ∣ w ∧ (m^2).totient = f) (cop : Nat.Coprime 9 (m^2))
    (numbers : 2^20*3^14 ∣ 6*f ∧ 10^202 < 6*f) :
    2^20*3^14 ∣ w.totient ∧ 10^202 < w.totient := by
  have hdiv := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd h9 h.1)
  rw [Nat.totient_mul cop,show Nat.totient 9 = 6 by decide,h.2] at hdiv
  exact ⟨numbers.1.trans hdiv,lt_of_lt_of_le numbers.2
    (Nat.le_of_dvd (Nat.totient_pos.mpr hw.pos) hdiv)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- At exact order two at the prime 3, a unique odd member at the upper
value forces the lower totient past the bound and forces the stated divisor. -/
theorem exact_nine_bound {w x : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) :
    2^20*3^14 ∣ w.totient ∧ 10^202 < w.totient := by
  have lower {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (u : ℕ)
      (valid : u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (6*u+1))
      (hp : (6*u+1).Prime) :=
    record_square h hp valid.2.2 (lower_square hw h9 h27 pair
      ((pow_dvd_pow_of_dvd valid.1 2).trans h.1) valid.2.1 hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  have seven := lower seed 1 (by decide) (by decide)
  by_cases h13 : 13 ∣ w
  · have sq := present_square (c := 12) (u := 1) hw h9 pair (Or.inr rfl)
      (by simp) (by decide) (by decide) h13
    have row2 := record_square seven (by decide : Nat.Prime 13) (by decide) sq
    have row3 := lower row2 7 (by decide) (by norm_num : Nat.Prime 43)
    have row4 := lower row3 13 (by decide) (by norm_num : Nat.Prime 79)
    have row5 := lower row4 91 (by decide) (by norm_num : Nat.Prime 547)
    have row6 := lower row5 553 (by decide) (by norm_num : Nat.Prime 3319)
    have row7 := lower row6 1027 (by decide) (by norm_num : Nat.Prime 6163)
    have row8 := lower row7 6163 (by decide) (by norm_num : Nat.Prime 36979)
    have row9 := lower row8 7111 (by decide) (by norm_num : Nat.Prime 42667)
    have row10 := lower row9 43141 (by decide) (by norm_num : Nat.Prime 258847)
    have row11 := lower row10 258853 (by decide) (by norm_num : Nat.Prime 1553119)
    have row12 := lower row11 262201 (by decide) (by norm_num : Nat.Prime 1573207)
    have row13 := lower row12 305773 (by decide) (by norm_num : Nat.Prime 1834639)
    have row14 := lower row13 309127 (by decide) (by norm_num : Nat.Prime 1854763)
    have row15 := lower row14 1855321 (by decide) (by norm_num : Nat.Prime 11131927)
    have row16 := lower row15 3370693 (by decide) (by norm_num : Nat.Prime 20224159)
    have row17 := lower row16 3408613 (by decide) (by norm_num : Nat.Prime 20451679)
    have row18 := lower row17 20671261 (by decide) cert_124027567
    have row19 := lower row18 23594851 (by decide) cert_141569107
    have row20 := lower row19 23598127 (by decide) cert_141588763
    exact finish hw h9 row20 (by decide) (by decide)
  · have hit := thirteen_in_upper hw h9 h27 h13 only
    have upper {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (u : ℕ)
        (valid : u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (12*u+1) ∧ 12*u+1 ≠ 13)
        (hp : (12*u+1).Prime) :=
      record_square h hp valid.2.2.1 (upper_square hw h9 h27 pair only h13 hit
        ((pow_dvd_pow_of_dvd valid.1 2).trans h.1) valid.2.1 valid.2.2.2 hp)
    have row2 := lower seven 7 (by decide) (by norm_num : Nat.Prime 43)
    have row3 := upper row2 301 (by decide) (by norm_num : Nat.Prime 3613)
    have row4 := upper row3 25291 (by decide) (by norm_num : Nat.Prime 303493)
    have row5 := upper row4 303493 (by decide) (by norm_num : Nat.Prime 3641917)
    have row6 := lower row5 3641917 (by decide) (by norm_num : Nat.Prime 21851503)
    have row7 := upper row6 21851503 (by decide) cert_262218037
    have row8 := upper row7 939614629 (by decide) cert_11275375549
    have row9 := upper row8 1096520209 (by decide) cert_13158242509
    have row10 := lower row9 484841148607 (by decide) cert_2909046891643
    have row11 := lower row10 2909046891643 (by decide) cert_17454281349859
    have row12 := lower row11 3394827654577 (by decide) cert_20368965927463
    have row13 := lower row12 3960632082421 (by decide) cert_23763792494527
    exact finish hw h9 row13 (by decide) (by decide)

/-- An integral-mean fibre {x,2x,y} with x odd and y four modulo eight
must satisfy the upper bounds whenever 27 does not divide y. -/
theorem mixed_three_bound {k x y : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hx : Odd x)
    (shape : s = {x,2*x,y}) (res : y % 8 = 4) (low : ¬ 27 ∣ y)
    (mean : 3 ∣ ∑ z ∈ s, z) : 2^21*3^14 ∣ k ∧ 2*10^202 < k := by
  have hx2 := Nat.odd_iff.mp hx
  have hm := (hs y).mp (by simp [shape])
  obtain ⟨hy,hyk⟩ := hm
  have h4 : 4 ∣ y := by omega
  have nx : x ≠ 2*x := by omega
  have ny : x ≠ y := by omega
  have nd : 2*x ≠ y := by omega
  have sum : ∑ z ∈ s, z = x + (2*x + y) := by simp [shape,nx,ny,nd]
  rw [sum] at mean
  have members (z : ℕ) (hz : 0 < z) (he : z.totient = y.totient) : z = x ∨ z = 2*x ∨ z = y := by
    simpa only [shape,Finset.mem_insert,Finset.mem_singleton] using (hs z).mpr ⟨hz,he.trans hyk⟩
  have iso (z : ℕ) (hz : 0 < z) (hz4 : 4 ∣ z) (he : z.totient = y.totient) : z = y := by
    have := members z hz he
    omega
  have form := OMA.R_oeis_a389860_R1.totient_isolation_divisibility y hy h4 (by omega) iso
  obtain ⟨w,rfl⟩ := h4
  have hw : Odd w := Nat.odd_iff.mpr (by omega)
  have h9 : 9 ∣ w := by omega
  have h27 : ¬ 27 ∣ w := by omega
  have phi (v : ℕ) (hv : Odd v) : (4*v).totient = 2*v.totient := by
    rw [Nat.totient_mul (hv.coprime_two_left.pow_left 2),show Nat.totient 4 = 2 by decide]
  have pair (z : ℕ) (hz : 0 < z) (he : z.totient = w.totient) : z = w ∨ z = 2*w := by
    by_cases h2 : 2 ∣ z
    · have h := iso (2*z) (by omega) (Nat.mul_dvd_mul_left 2 h2) (by
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2,phi w hw,he])
      exact Or.inr (by omega)
    · have ho : Odd z := Nat.odd_iff.mpr (by omega)
      have h := iso (4*z) (by omega) (dvd_mul_right 4 z) (by rw [phi z ho,phi w hw,he])
      exact Or.inl (by omega)
  have only (z : ℕ) (hz : Odd z) (he : z.totient = 2*w.totient) : z = x := by
    have mem := members z hz.pos (he.trans (phi w hw).symm)
    have := Nat.odd_iff.mp hz
    omega
  obtain ⟨hd,hl⟩ := exact_nine_bound hw h9 h27 pair only
  rw [← hyk,phi w hw]
  exact ⟨Nat.mul_dvd_mul_left 2 hd,Nat.mul_lt_mul_of_pos_left hl (by decide)⟩

/-- The case where at least three factors of 3 divide the odd lower member. -/
def H1 : Prop := ∀ w x : ℕ, Odd w → 27 ∣ w → 8 ∣ w.totient →
  (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w) →
  Odd x → x.totient = 2*w.totient → ∃ z : ℕ, Odd z ∧ z.totient = 2*w.totient ∧ z ≠ x

/-- The exact-order-two case restricted to the remaining totient values. -/
def H2 : Prop := ∀ w x : ℕ, Odd w → 63 ∣ w → ¬ 27 ∣ w →
  2^20*3^14 ∣ w.totient → 10^202 < w.totient →
  (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w) →
  Odd x → x.totient = 2*w.totient → ∃ z : ℕ, Odd z ∧ z.totient = 2*w.totient ∧ z ≠ x

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H3_R2.H2 := by
  intro high low w x hw shape h8 pair hx he
  by_cases h27 : 27 ∣ w
  · exact high w x hw h27 h8 pair hx he
  · have h63 := shape.resolve_left h27
    by_contra bad
    have only (z : ℕ) (hz : Odd z) (heq : z.totient = 2*w.totient) : z = x := by
      by_contra hn
      exact bad ⟨z,hz,heq,hn⟩
    obtain ⟨hd,hl⟩ := exact_nine_bound hw ((by decide : 9 ∣ 63).trans h63) h27 pair only
    exact bad (low w x hw h63 h27 hd hl pair hx he)

end OMA.R_oeis_a389860_R1_H3_R2_H2_R1
