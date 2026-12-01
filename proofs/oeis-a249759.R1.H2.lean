import OMAReductions.R_oeis_a249759_R1

-- Step oeis-a249759.R1.H2: hypothesis H2 of reduction oeis-a249759.R1
-- Credit: @Jacklinge12
-- H2 := ∀ n : ℕ, Nat.nth (· ∈ A249761) n = 2 * Nat.nth (· ∈ S) n - 3

/-! Proof idea. By `S_struct`, every p in S is 2^e + 1, so sigma(p - 1) = 2^(e+1) - 1 = 2p - 3.
Hence A249761 is the image of S under p ↦ 2p - 3, an injective and increasing map on S (all terms
are at least 3). The n-th terms then correspond: `Nat.nth_comp_of_strictMono` with f i = 2i + 3
(2i + 3 lies in A249761 exactly when i + 3 lies in S) and `Nat.nth_add` with shift 3. Past the
last term (finite case) both sides are 0, since the two sets have the same size. -/

namespace OMA.A249759H2

open OMA.S_oeis_a249759 OMA.R_oeis_a249759_R1

lemma S_three_le (p : ℕ) (hp : p ∈ S) : 3 ≤ p := by
  obtain ⟨e, he1, hpe, -⟩ := S_struct p hp
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
  omega

lemma sigma_eq (p : ℕ) (hp : p ∈ S) : ArithmeticFunction.sigma 1 (p - 1) = 2 * p - 3 := by
  obtain ⟨e, he1, hpe, -⟩ := S_struct p hp
  have hp1 : p - 1 = 2 ^ e := by rw [hpe, Nat.add_sub_cancel]
  rw [hp1, sig2, pow_succ]
  have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rw [hpe]
  generalize 2 ^ e = t at *
  omega

lemma A_eq : A249761 = (fun p => 2 * p - 3) '' S := by
  ext q
  constructor
  · rintro ⟨hq, p, hp, hs⟩
    have hpS : p ∈ S := ⟨hp, by rw [hs]; exact hq⟩
    exact ⟨p, hpS, by rw [← hs, sigma_eq p hpS]⟩
  · rintro ⟨p, hpS, rfl⟩
    refine ⟨?_, p, hpS.1, sigma_eq p hpS⟩
    show (2 * p - 3).Prime
    rw [← sigma_eq p hpS]
    exact hpS.2

lemma injOn : Set.InjOn (fun p => 2 * p - 3) S := by
  intro a ha b hb h
  have := S_three_le a ha
  have := S_three_le b hb
  simp only at h
  omega

lemma mem_A_iff (i : ℕ) : 2 * i + 3 ∈ A249761 ↔ i + 3 ∈ S := by
  rw [A_eq]
  constructor
  · rintro ⟨p, hp, h⟩
    have := S_three_le p hp
    simp only at h
    have hpi : p = i + 3 := by omega
    rw [← hpi]
    exact hp
  · intro h
    exact ⟨i + 3, h, by simp only; omega⟩

lemma A_range (q : ℕ) (hq : q ∈ A249761) : q ∈ Set.range (fun i => 2 * i + 3) := by
  rw [A_eq] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have := S_three_le p hp
  exact ⟨p - 3, by simp only; omega⟩

lemma S_finite_of_A (h : A249761.Finite) : S.Finite := by
  rw [A_eq] at h
  exact Set.Finite.of_finite_image h injOn

lemma A_finite_of_S (h : S.Finite) : A249761.Finite := by
  rw [A_eq]
  exact h.image _

lemma card_eq (hA : A249761.Finite) (hS : S.Finite) : hA.toFinset.card = hS.toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card A249761 hA, ← Set.ncard_eq_toFinset_card S hS, A_eq]
  exact injOn.ncard_image

lemma card_eq' (hA : (Set.ofPred (· ∈ A249761)).Finite) (hS : (Set.ofPred (· ∈ S)).Finite) :
    hA.toFinset.card = hS.toFinset.card := card_eq hA hS

end OMA.A249759H2

open OMA.S_oeis_a249759 OMA.R_oeis_a249759_R1 OMA.A249759H2 in
theorem OMA.solution : OMA.R_oeis_a249759_R1.H2 := by
  intro n
  by_cases hn : ∀ hf : (Set.ofPred (· ∈ S)).Finite, n < hf.toFinset.card
  · -- n is a valid index of S
    have hmemS : Nat.nth (· ∈ S) n ∈ S := Nat.nth_mem n hn
    have hne : Nat.nth (· ∈ S) n ≠ 0 := by
      have := S_three_le _ hmemS
      omega
    have h0 : ∀ k < 3, ¬ (k ∈ S) := by
      intro k hk hkS
      have := S_three_le k hkS
      omega
    have hshift := Nat.nth_add (p := (· ∈ S)) (m := 3) h0 hne
    have hnA : ∀ hf : (Set.ofPred (· ∈ A249761)).Finite, n < hf.toFinset.card := by
      intro hf
      have hS : S.Finite := S_finite_of_A hf
      have h1 := hn hS
      have h2 := card_eq' hf hS
      omega
    have hcomp := Nat.nth_comp_of_strictMono (p := (· ∈ A249761)) (n := n)
      (f := fun i => 2 * i + 3) (fun a b hab => by simp only; omega) A_range hnA
    simp only [mem_A_iff] at hcomp
    omega
  · -- past the last term of S: both sides are 0
    push Not at hn
    obtain ⟨hf, hle⟩ := hn
    have hS0 : Nat.nth (· ∈ S) n = 0 := Nat.nth_of_card_le hf hle
    have hA : (Set.ofPred (· ∈ A249761)).Finite := A_finite_of_S hf
    have hA0 : Nat.nth (· ∈ A249761) n = 0 := by
      apply Nat.nth_of_card_le hA
      have := card_eq' hA hf
      omega
    rw [hS0, hA0]
