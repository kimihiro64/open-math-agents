import OMAReductions.R_oeis_a387959_R1

-- Reduction oeis-a387959.R1.H1.R1 of step oeis-a387959.R1.H1
-- Credit: @kimihiro64

namespace OMA.R_oeis_a387959_R1_H1_R1

open OMA.S_oeis_a387959 OMA.R_oeis_a387959_R1

theorem residue_capacity {n m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hdm : d ∣ m)
    (hi : Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)) :
    n - 1 ≤ (m / d) * ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d)).card := by
  let r := fun i : ℕ => (prime i - 1) ^ 2 % m
  let f := fun i : ℕ => (r i / d, r i % d)
  have hmap : Set.MapsTo f (↑(Finset.Icc 2 n) : Set ℕ)
      (↑((Finset.range (m / d)).product ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d))) : Set (ℕ × ℕ)) := by
    intro i hi'
    have him : 2 ≤ i ∧ i ≤ n := by simpa using hi'
    have hp : (prime i).Prime := prime_prime i
    have hpr : 2 < prime i := by
      have hfirst : prime 1 = 2 := by simp [prime]
      rw [← hfirst]
      exact prime_lt (by decide) (by omega)
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    let x := (prime i - 1) / 2
    have hx : prime i - 1 = 2 * x := by dsimp [x]; omega
    have hlt : r i < m := Nat.mod_lt _ hm
    have hq : r i / d < m / d := by
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      obtain ⟨k, hk⟩ := hdm
      have he : m / d * d = m := by
        rw [hk, Nat.mul_div_cancel_left _ hd, Nat.mul_comm]
      simpa only [he] using hlt
    show f i ∈ ((Finset.range (m / d)).product ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d)))
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr hq, ?_⟩
    show r i % d ∈ ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d))
    refine Finset.mem_image.mpr ⟨x % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    have he := ((Nat.mod_modEq x d).mul_left 2).pow 2
    change (2 * (x % d)) ^ 2 % d = (2 * x) ^ 2 % d at he
    simpa only [r, hx, Nat.mod_mod_of_dvd _ hdm] using he
  have hinj : (↑(Finset.Icc 2 n) : Set ℕ).InjOn f := by
    intro i hmi j hmj he
    have hai : 2 ≤ i ∧ i ≤ n := by simpa using hmi
    have haj : 2 ≤ j ∧ j ≤ n := by simpa using hmj
    apply hi ⟨by omega, hai.2⟩ ⟨by omega, haj.2⟩
    change r i = r j
    have hdiv : r i / d = r j / d := congrArg Prod.fst he
    have hmod : r i % d = r j % d := congrArg Prod.snd he
    calc
      r i = r i % d + d * (r i / d) := (Nat.mod_add_div _ _).symm
      _ = r j % d + d * (r j / d) := by rw [hmod, hdiv]
      _ = r j := Nat.mod_add_div _ _
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  simpa [Nat.card_Icc] using hc

/-- A prime modulus among the first n primes collides with the first square. -/
theorem collision_at_earlier_prime {m n : ℕ} (hm : m.Prime) (hm2 : 2 < m)
    (hn : 1 ≤ n) (hb : m ≤ prime n) :
    ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n) := by
  let j := Nat.count Nat.Prime m + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hpm : prime j = m := by simpa [j, prime] using Nat.nth_count hm
  have hjn : j ≤ n := by
    by_contra! h
    exact (not_lt_of_ge hb) (by simpa only [hpm] using prime_lt hn h)
  have hfirst : prime 1 = 2 := by simp [prime]
  have hjne : j ≠ 1 := by
    intro h
    rw [h, hfirst] at hpm
    omega
  intro hi
  apply hjne
  apply hi (show j ∈ Set.Icc 1 n from ⟨hj, hjn⟩) (show 1 ∈ Set.Icc 1 n from ⟨le_rfl, hn⟩)
  change (prime j - 1) ^ 2 % m = (prime 1 - 1) ^ 2 % m
  rw [hpm, hfirst]
  change (m - 1) ^ 2 ≡ 1 [MOD m]
  apply Nat.modEq_iff_dvd.mpr
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
  refine ⟨2 - (m : ℤ), ?_⟩
  ring

/-- For a modulus divisible by twelve the even squares have only two slots per block. -/
theorem twelve_capacity {n m : ℕ} (hm : 0 < m) (hd : 12 ∣ m)
    (hi : Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)) :
    n - 1 ≤ (m / 12) * 2 := by
  have h := residue_capacity hm (by decide : 0 < 12) hd hi
  have hs : ((Finset.range 12).image (fun x : ℕ => (2 * x) ^ 2 % 12)).card = 2 := by decide
  simpa only [hs] using h

def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 9} : Finset ℕ) →
    n ≤ m → m ≤ prime n → Even m → ¬ m.Prime → (∀ d : ℕ, 0 < d → d ∣ m → n - 1 ≤ (m / d) * ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d)).card) →
    ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)

def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ∉ ({1, 2, 4, 9} : Finset ℕ) →
    n ≤ m → m ≤ prime n → Odd m → ¬ m.Prime → (∀ d : ℕ, 0 < d → d ∣ m → n - 1 ≤ (m / d) * ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d)).card) →
    ¬ Set.InjOn (fun i => (prime i - 1) ^ 2 % m) (Set.Icc 1 n)

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1.H1 := by
  intro h1 h2 n hn hnexc m hnm hmp hinj
  have hxm : 2 < m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnexc
    omega
  have hcomp : ¬ m.Prime := fun hp => collision_at_earlier_prime hp hxm hn hmp hinj
  have hcap : (∀ d : ℕ, 0 < d → d ∣ m → n - 1 ≤ (m / d) * ((Finset.range d).image (fun x : ℕ => (2 * x) ^ 2 % d)).card) := fun _ hd hdm => residue_capacity (by omega) hd hdm hinj
  rcases Nat.even_or_odd m with he | ho
  · exact h1 n m hn hnexc hnm hmp he hcomp hcap hinj
  · exact h2 n m hn hnexc hnm hmp ho hcomp hcap hinj

end OMA.R_oeis_a387959_R1_H1_R1
