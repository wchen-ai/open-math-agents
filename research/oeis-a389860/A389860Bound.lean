import OMAReductions.R_oeis_a389860_R1_H1_R2
import OMAReductions.R_oeis_a389860_R1_H3_R2_H2_R1
import OMAReductions.R_oeis_a389860_R1_H2_R2

/-! The bounded and divisibility cases of the original A389860 conjecture. -/

namespace A389860

/-- Both parity cases for an integral-mean fibre of size three. -/
theorem three_integral_obstruction {k : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k)
    (hc : s.card = 3) (mean : 3 ∣ ∑ z ∈ s, z) :
    (2^40 ∣ k ∨ 2^20*3^14 ∣ k) ∧ 10^203 < k := by
  obtain ⟨_,hall | ⟨x,y,hx,_,_,_,_,shape⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (n := 3) (by decide) s hs hc mean
  · obtain ⟨hd,hl⟩ := OMA.R_oeis_a389860_R1_H2_R2.all_four_bound s hs hc hall mean
    exact ⟨Or.inr ((by decide : 2^20*3^14 ∣ 2^24*3^15).trans hd),hl⟩
  · have use (out : k ≤ 2*10^203 ∨ ¬ 2^40 ∣ k) : 2^20*3^14 ∣ k ∧ 10^203 < k := by
      obtain ⟨z,hz,sz⟩ := OMA.R_oeis_a389860_R1_H1_R2.three_with_odd out s hs hc
        (by simp [shape] : x ∈ s) hx
      exact OMA.R_oeis_a389860_R1_H3_R2_H2_R1.all_mixed_four_mod_eight s hs hx sz hz mean
    by_cases hd : 2^40 ∣ k
    · refine ⟨Or.inl hd,?_⟩
      by_contra! h
      exact (Nat.not_lt_of_ge h) (use (Or.inl (by omega))).2
    · obtain ⟨d,l⟩ := use (Or.inr hd)
      exact ⟨Or.inr d,l⟩

/-- For every counterexample in the original multiplicities, the totient
is divisible by 2^20 and larger than 10^203. -/
theorem integral_mean_bound {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k)
    (hc : s.card = n) (mean : n ∣ ∑ z ∈ s, z) : 2^20 ∣ k ∧ 10^203 < k := by
  by_cases three : n = 3
  · rw [three] at hc mean
    obtain ⟨hd,hl⟩ := three_integral_obstruction s hs hc mean
    exact ⟨hd.elim (fun h => (by decide : 2^20 ∣ 2^40).trans h)
      (fun h => (dvd_mul_right (2^20) (3^14)).trans h),hl⟩
  · obtain ⟨hd,hl⟩ := OMA.R_oeis_a389860_R1_H1_R2.one_two_integral_bound (by omega : n = 1 ∨ n = 2)
      s hs hc mean
    exact ⟨(by decide : 2^20 ∣ 2^39).trans hd,hl⟩

/-- A389860 for every value through 10^203, and at every size when 2^20
does not divide the totient value. -/
theorem no_integral_mean_through {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (outside : k ≤ 10^203 ∨ ¬ 2^20 ∣ k) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hc : s.card = n) :
    ¬ n ∣ ∑ z ∈ s, z := by
  intro mean
  obtain ⟨hd,hl⟩ := integral_mean_bound hn s hs hc mean
  exact outside.elim (fun h => (Nat.not_lt_of_ge h) hl) (fun h => h hd)

end A389860

#print axioms A389860.three_integral_obstruction
#print axioms A389860.integral_mean_bound
#print axioms A389860.no_integral_mean_through
