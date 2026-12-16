import OMAReductions.R_Erdos402_erdos_402_variants_equality_R2

/-!
# Equality in Graham's gcd problem via two divisor clusters

For a pair with reduced entries a > b and a+b prime, remove the gcd
of the entire set of multipliers. Each normalized multiplier now divides
ab. Its projections onto a and b belong to separate short intervals of
divisors. The product of the two maximum counts bounds the multiplicity
even when neither interval is a singleton.

This eliminates the unknown set A and the maximum repeat height from
both remaining prime-window estimates. Alternatively, put d = 2n-p
and F = sum of floor(d^2/(n*k)) for 1 <= k <= d^2/n. The total excess
is at most F + F^2/4. To see this anchor each cluster at its first
divisor, write the ratio to each later divisor as u/v in lowest terms,
and put m = k*u*v. The two entries v < u lie in a short interval
ending at floor(sqrt(n/k)). The two halves use disjoint values of m.
The cutoff follows the two ranges
in Balasubramanian and Soundararajan, Acta Arithmetica 75 (1996), 1-38.
-/

-- Credit: @kimihiro64
-- Uses: #939609 #939611 #939501 #939535
namespace OMA.R_Erdos402_erdos_402_variants_equality_R2_H1_R1

-- Small cases and classification with a large prime by @enriquegil50.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7af793238859139a38a3d47765b078e060a7c1bc/reductions/Erdos402.erdos_402.variants.equality.R1.lean (via LTS Wiki)
lemma divides_scale_from_factors {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (D : ℕ) (hD : ∀ a ∈ A, ∀ k ∈ Finset.Icc 1 A.card, k ∣ a → k ∣ D)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    ∀ a ∈ A, a ∣ D := by
  intro a ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have hn : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  have H : a ∣ A.gcd (fun b => D * id b) := by
    apply Finset.dvd_gcd_iff.mpr
    intro b hb
    let g := a.gcd b
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left b ha0
    have hga : g ∣ a := Nat.gcd_dvd_left a b
    have hgb : g ∣ b := Nat.gcd_dvd_right a b
    have hmul : a ≤ g * A.card := by
      exact_mod_cast (div_le_iff₀ hn).mp (h a ha b hb)
    have he : a / g * g = a := Nat.div_mul_cancel hga
    have hle : a / g ≤ A.card := by
      exact Nat.le_of_mul_le_mul_right (by simpa [he, Nat.mul_comm g] using hmul : a / g * g ≤ A.card * g) hg0
    have hpos : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha0 hga) hg0
    rw [← he]
    exact Nat.mul_dvd_mul (hD a ha _ (Finset.mem_Icc.mpr ⟨hpos, hle⟩) (Nat.div_dvd_of_dvd hga)) hgb
  rw [Finset.gcd_mul_left (f := id), hg] at H
  simpa using H

lemma divides_scale {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (D : ℕ) (hD : ∀ k ∈ Finset.Icc 1 A.card, k ∣ D)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    ∀ a ∈ A, a ∣ D := by
  exact divides_scale_from_factors h0 hne hg D (fun _ _ k hk _ => hD k hk) h

lemma small_cases {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 4)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  have hD : ∀ k ∈ Finset.Icc 1 A.card, k ∣ 12 := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk4 : k ≤ 4 := hk2.trans hn
    interval_cases k <;> decide
  have sub : A ⊆ Nat.divisors 12 := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨divides_scale h0 hne hg 12 hD h a ha, by decide⟩
  have cert : ∀ B ∈ (Nat.divisors 12).powerset, B.Nonempty → B.card ≤ 4 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨
       B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨
       B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powerset.mpr sub) hne hn hg
  intro a ha b hb
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hp).mp (h a ha b hb)

lemma interval_of_one {A : Finset ℕ} (h0 : 0 ∉ A) (h1 : 1 ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card := by
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨1,h1⟩
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    have ha0 := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha) : a ≠ 0)
    have hu : (a : ℚ) ≤ A.card := by simpa using (div_le_iff₀ hp).mp (h a ha 1 h1)
    exact Finset.mem_Icc.mpr ⟨ha0, by exact_mod_cast hu⟩
  · simp

lemma reciprocal_of_top {A : Finset ℕ} (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    {m : ℕ} (hm : m ∈ A) (htop : ∀ a ∈ A, a ∣ m)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) := by
  let I := Finset.Icc 1 A.card
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hm))
  have hp : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr ⟨m,hm⟩
  have inv (a : ℕ) (ha : a ∈ A) : m / (m / a) = a := by
    exact Nat.div_div_self (htop a ha) (by omega)
  have hsub : A.image (m / ·) ⊆ I := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
    have hb : m ≤ a * A.card := by
      have hh := (div_le_iff₀ hp).mp (h m hm a ha)
      rw [Nat.gcd_eq_right (htop a ha)] at hh
      exact_mod_cast hh
    have he := Nat.div_mul_cancel (htop a ha)
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm0 (htop a ha)) ha0,
      Nat.le_of_mul_le_mul_right (by simpa only [he, Nat.mul_comm a] using hb : m / a * a ≤ A.card * a) ha0⟩
  have himg : A.image (m / ·) = I := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn]
    · simp [I]
    · intro a ha b hb heq
      simpa only [inv a ha, inv b hb] using congrArg (m / ·) heq
  have hd1 : I.lcm id ∣ m := by
    apply Finset.lcm_dvd
    intro k hk
    rw [← himg] at hk
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
    exact Nat.div_dvd_of_dvd (htop a ha)
  have hd2 : m ∣ I.lcm id := divides_scale h0 ⟨m,hm⟩ hg _ (fun k hk => Finset.dvd_lcm (f := id) hk) h m hm
  have heq := Nat.dvd_antisymm hd2 hd1
  change A = I.image (I.lcm id / ·)
  rw [← heq]
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact Finset.mem_image.mpr ⟨m/a, hsub (Finset.mem_image_of_mem _ ha), inv a ha⟩
  · exact (Finset.card_image_le).trans (by simp [I])

lemma two_sides {X Y : Finset ℕ} {n : ℕ} (hx : X.Nonempty) (hy : Y.Nonempty)
    (hx0 : 0 ∉ X) (hy0 : 0 ∉ Y) (hn : 5 ≤ n) (hs : X.card + Y.card = n)
    (hprod : ∀ x ∈ X, ∀ y ∈ Y, x*y ≤ n) : X.card = 1 ∨ Y.card = 1 := by
  have bound {S : Finset ℕ} (hsn : S.Nonempty) (hz : 0 ∉ S) : S.card ≤ S.max' hsn := by
    have sub : S ⊆ Finset.Icc 1 (S.max' hsn) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun e => hz (e ▸ hx)), S.le_max' x hx⟩
    simpa using Finset.card_le_card sub
  have hp := (Nat.mul_le_mul (bound hx hx0) (bound hy hy0)).trans
    (hprod _ (X.max'_mem hx) _ (Y.max'_mem hy))
  have hxpos := Finset.card_pos.mpr hx
  have hypos := Finset.card_pos.mpr hy
  by_contra! bad
  obtain ⟨r, hr⟩ : ∃ r, X.card = r+2 := ⟨X.card-2, by omega⟩
  obtain ⟨s, ht⟩ : ∃ s, Y.card = s+2 := ⟨Y.card-2, by omega⟩
  rw [hr, ht] at hs hp
  nlinarith [Nat.zero_le (r*s)]

lemma large_prime {A : Finset ℕ} (h0 : 0 ∉ A) (hg : A.gcd id = 1) (hn : 5 ≤ A.card)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b)
    {p : ℕ} (hp : p.Prime) (hp2 : A.card < 2*p) (hw : ∃ a ∈ A, p ∣ a) :
    1 ∈ A ∨ ∃ m ∈ A, ∀ a ∈ A, a ∣ m := by
  let C := A.filter (fun x => p ∣ x)
  let V := A.filter (fun x => ¬ p ∣ x)
  obtain ⟨a, ha, hpa⟩ := hw
  have cn : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,hpa⟩⟩
  have vn : V.Nonempty := by
    by_contra! empty
    have hall : p ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      by_contra bad
      have hv : x ∈ V := Finset.mem_filter.mpr ⟨hx,bad⟩
      simp [empty] at hv)
    exact hp.not_dvd_one (hg ▸ hall)
  have pos {a : ℕ} (ha : a ∈ A) : 0 < a := Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have hnq : (0 : ℚ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have ratios (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) : a ≤ (a.gcd b)*A.card := by
    exact_mod_cast (div_le_iff₀ hnq).mp (h a ha b hb)
  have cross {c v : ℕ} (hc : c ∈ C) (hv : v ∈ V) : c / p = c.gcd v := by
    obtain ⟨hcA,hpc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hvA,hpv⟩ := Finset.mem_filter.mp hv
    let d := c.gcd v
    have hd : 0 < d := Nat.gcd_pos_of_pos_left v (pos hcA)
    have he : c/d*d = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
    have hqpos := Nat.div_pos (Nat.gcd_le_left v (pos hcA)) hd
    have hqle : c/d ≤ A.card := Nat.le_of_mul_le_mul_right
      (by simpa only [he, Nat.mul_comm A.card] using ratios c v hcA hvA : c/d*d ≤ A.card*d) hd
    have hpd : ¬ p ∣ d := fun k => hpv (k.trans (Nat.gcd_dvd_right c v))
    have hdiv : p ∣ c/d := (hp.dvd_mul.mp (he.symm ▸ hpc)).resolve_right hpd
    obtain ⟨k,hk⟩ := hdiv
    have hk1 : k = 1 := by
      have : 0 < p*k := hk ▸ hqpos
      by_contra hne
      have hk2 : 2 ≤ k := by cases k <;> simp_all; omega
      have := Nat.mul_le_mul_left p hk2
      omega
    rw [hk, hk1, mul_one] at he
    change c/p = d
    rw [←he, Nat.mul_div_cancel_left _ hp.pos]
  let g := V.gcd id
  have gd {v : ℕ} (hv : v ∈ V) : g ∣ v := Finset.gcd_dvd hv
  have gp : 0 < g := by
    obtain ⟨v,hv⟩ := vn
    exact Nat.pos_of_dvd_of_pos (gd hv) (pos (Finset.mem_filter.mp hv).1)
  have cg {c : ℕ} (hc : c ∈ C) : c/p ∣ g := Finset.dvd_gcd (fun v hv => by
    change c/p ∣ v
    rw [cross hc hv]
    exact Nat.gcd_dvd_right c v)
  have pc {c : ℕ} (hc : c ∈ C) : p*(c/p) = c := Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2
  have cD {c : ℕ} (hc : c ∈ C) : c ∣ p*g := pc hc ▸ Nat.mul_dvd_mul_left p (cg hc)
  have dpos : 0 < p*g := Nat.mul_pos hp.pos gp
  let X := C.image ((p*g) / ·)
  let Y := V.image (· / g)
  have xc : X.card = C.card := Finset.card_image_of_injOn (by
    intro c hc d hd e
    simpa only [Nat.div_div_self (cD hc) dpos.ne', Nat.div_div_self (cD hd) dpos.ne'] using congrArg ((p*g) / ·) e)
  have yc : Y.card = V.card := Finset.card_image_of_injOn (by
    intro v hv w hw e
    exact (Nat.div_left_inj (gd hv) (gd hw)).mp e)
  have xz {c : ℕ} (hc : c ∈ C) : 0 < p*g/c := Nat.div_pos (Nat.le_of_dvd dpos (cD hc)) (pos (Finset.mem_filter.mp hc).1)
  have yz {v : ℕ} (hv : v ∈ V) : 0 < v/g := Nat.div_pos (Nat.le_of_dvd (pos (Finset.mem_filter.mp hv).1) (gd hv)) gp
  have nxy : X.card + Y.card = A.card := by rw [xc, yc]; exact Finset.card_filter_add_card_filter_not (fun x => p ∣ x)
  have prod {c v : ℕ} (hc : c ∈ C) (hv : v ∈ V) : (p*g/c)*(v/g) ≤ A.card := by
    let d := c.gcd v
    have hd : 0 < d := Nat.gcd_pos_of_pos_left v (pos (Finset.mem_filter.mp hc).1)
    have he : p*d = c := by simpa only [d, ←cross hc hv] using pc hc
    have f : (p*g/c)*d = g := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc p*((p*g/c)*d) = (p*g/c)*(p*d) := by ring
           _ = p*g := by rw [he, Nat.div_mul_cancel (cD hc)]
    apply Nat.le_of_mul_le_mul_right _ hd
    calc (p*g/c)*(v/g)*d = (v/g)*((p*g/c)*d) := by ring
         _ = v := by rw [f, Nat.div_mul_cancel (gd hv)]
         _ ≤ A.card*d := by simpa [d, Nat.gcd_comm, Nat.mul_comm] using ratios v c (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hc).1
  have single := two_sides (cn.image _) (vn.image _)
    (by rintro hmem; obtain ⟨c,hc,e⟩ := Finset.mem_image.mp hmem; exact (xz hc).ne' e)
    (by rintro hmem; obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hmem; exact (yz hv).ne' e)
    hn nxy (by intro x hx y hy; obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy; exact prod hc hv)
  have ps : p ≤ A.card := by
    obtain ⟨c,hc⟩ := cn
    obtain ⟨v,hv⟩ := vn
    have hh := ratios c v (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hv).1
    rw [←cross hc hv, ←pc hc] at hh
    have hp0 : 0 < c/p := Nat.div_pos (Nat.le_of_dvd (pos (Finset.mem_filter.mp hc).1) (Finset.mem_filter.mp hc).2) hp.pos
    apply Nat.le_of_mul_le_mul_right _ hp0
    calc p*(c/p) = c := pc hc
         _ ≤ (c/p)*A.card := by simpa only [pc hc] using hh
         _ = A.card*(c/p) := Nat.mul_comm _ _
  change X.card = 1 ∨ Y.card = 1 at single
  rw [xc,yc] at single
  rcases single with hc1 | hv1
  · left
    obtain ⟨c,hcset⟩ := Finset.card_eq_one.mp hc1
    have hc : c ∈ C := hcset ▸ Finset.mem_singleton_self c
    have hdvd : c/p ∣ A.gcd id := Finset.dvd_gcd (fun x hx => by
      by_cases k : p ∣ x
      · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx,k⟩
        have e : x = c := Finset.mem_singleton.mp (hcset ▸ hxC)
        change c/p ∣ x
        rw [e]
        exact Nat.div_dvd_of_dvd (Finset.mem_filter.mp hc).2
      · exact (cg hc).trans (gd (Finset.mem_filter.mpr ⟨hx,k⟩)))
    rw [hg] at hdvd
    have hone : c/p = 1 := Nat.eq_one_of_dvd_one hdvd
    have hi : A = Finset.Icc 1 A.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        refine Finset.mem_Icc.mpr ⟨pos hx, ?_⟩
        by_cases k : p ∣ x
        · have hxC : x ∈ C := Finset.mem_filter.mpr ⟨hx,k⟩
          have e : x = c := Finset.mem_singleton.mp (hcset ▸ hxC)
          have ec : p = c := by simpa only [hone,mul_one] using pc hc
          simpa only [e, ←ec] using ps
        · have hv : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
          simpa only [Nat.gcd_comm x c, ←cross hc hv, hone, one_mul] using ratios x c hx (Finset.mem_filter.mp hc).1
      · simp
    exact hi.symm ▸ Finset.mem_Icc.mpr ⟨by decide, by omega⟩
  · right
    obtain ⟨v,hvset⟩ := Finset.card_eq_one.mp hv1
    have hv : v ∈ V := hvset ▸ Finset.mem_singleton_self v
    have gv : g = v := by simp [g,hvset]
    have divA (x : ℕ) (hx : x ∈ A) : x ∣ p*g := by
      by_cases k : p ∣ x
      · exact cD (Finset.mem_filter.mpr ⟨hx,k⟩)
      · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
        have e : x = v := Finset.mem_singleton.mp (hvset ▸ hxV)
        simp [e,gv]
    have imageEq : A.image ((p*g)/·) = Finset.Icc 1 A.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
        refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd dpos (divA x hx)) (pos hx),?_⟩
        by_cases k : p ∣ x
        · have h1 : v/g = 1 := by rw [gv, Nat.div_self (pos (Finset.mem_filter.mp hv).1)]
          simpa only [h1,mul_one] using prod (Finset.mem_filter.mpr ⟨hx,k⟩) hv
        · have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx,k⟩
          have e : x = g := (Finset.mem_singleton.mp (hvset ▸ hxV)).trans gv.symm
          simpa only [e,Nat.mul_div_cancel _ gp] using ps
      · rw [Finset.card_image_of_injOn]
        · simp
        · intro x hx y hy e
          simpa only [Nat.div_div_self (divA x hx) dpos.ne',Nat.div_div_self (divA y hy) dpos.ne'] using congrArg ((p*g)/·) e
    have one : 1 ∈ A.image ((p*g)/·) := imageEq.symm ▸ Finset.mem_Icc.mpr ⟨by decide,by omega⟩
    obtain ⟨m,hm,he⟩ := Finset.mem_image.mp one
    have me : m = p*g := by simpa only [he, one_mul] using Nat.div_mul_cancel (divA m hm)
    exact ⟨m,hm,fun a ha => me.symm ▸ divA a ha⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma through_eight {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 8)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  by_cases hs : A.card ≤ 4
  · exact small_cases h0 hne hg hs h
  by_cases hp : ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a ∈ A, p ∣ a
  · obtain ⟨p,hpr,hp2,hw⟩ := hp
    rcases large_prime h0 hg (by omega) h hpr hp2 hw with hone | ⟨m,hm,ht⟩
    · exact Or.inl (interval_of_one h0 hone h)
    · exact Or.inr (Or.inl (reciprocal_of_top h0 hg hm ht h))
  have hd : ∀ a ∈ A, a ∣ 24 := by
    apply divides_scale_from_factors h0 hne hg 24 _ h
    intro a ha k hk hka
    obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
    have hk9 := hkn.trans hn
    interval_cases k <;> first | decide | exact (hp ⟨5, by decide, by omega, a, ha, hka⟩).elim | exact (hp ⟨7, by decide, by omega, a, ha, hka⟩).elim
  have cert : ∀ B ∈ (Nat.divisors 24).powerset, B.Nonempty → B.card ≤ 8 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨ B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨ B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powerset.mpr (fun a ha => Nat.mem_divisors.mpr ⟨hd a ha, by decide⟩)) hne hn hg
  intro a ha b hb
  have hpq : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hpq).mp (h a ha b hb)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma through_nine {A : Finset ℕ} (h0 : 0 ∉ A) (hne : A.Nonempty)
    (hg : A.gcd id = 1) (hn : A.card ≤ 9)
    (h : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) :
    A = Finset.Icc 1 A.card ∨
  A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
  A = {2, 3, 4, 6} := by
  by_cases hs : A.card ≤ 8
  · exact through_eight h0 hne hg hs h
  by_cases hp : ∃ p : ℕ, p.Prime ∧ A.card < 2*p ∧ ∃ a ∈ A, p ∣ a
  · obtain ⟨p,hpr,hp2,hw⟩ := hp
    rcases large_prime h0 hg (by omega) h hpr hp2 hw with hone | ⟨m,hm,ht⟩
    · exact Or.inl (interval_of_one h0 hone h)
    · exact Or.inr (Or.inl (reciprocal_of_top h0 hg hm ht h))
  have hd : ∀ a ∈ A, a ∣ 72 := by
    apply divides_scale_from_factors h0 hne hg 72 _ h
    intro a ha k hk hka
    obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
    have hk9 := hkn.trans hn
    interval_cases k <;> first | decide | exact (hp ⟨5, by decide, by omega, a, ha, hka⟩).elim | exact (hp ⟨7, by decide, by omega, a, ha, hka⟩).elim
  have cert : ∀ B ∈ (Nat.divisors 72).powersetCard 9, B.Nonempty → B.card ≤ 9 →
      B.gcd id = 1 → (∀ a ∈ B, ∀ b ∈ B, a ≤ a.gcd b * B.card) →
      (B = Finset.Icc 1 B.card ∨ B = (Finset.Icc 1 B.card).image ((Finset.Icc 1 B.card).lcm id / ·) ∨ B = {2,3,4,6}) := by decide
  apply cert A (Finset.mem_powersetCard.mpr ⟨fun a ha => Nat.mem_divisors.mpr ⟨hd a ha, by decide⟩, by omega⟩) hne hn hg
  intro a ha b hb
  have hpq : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  exact_mod_cast (div_le_iff₀ hpq).mp (h a ha b hb)


open Finset

-- Residue counting by @justusklocke-cloud.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7af793238859139a38a3d47765b078e060a7c1bc/reductions/Erdos402.erdos_402.variants.equality.R1.H1.R1.lean (via LTS Wiki)
private theorem reduced_le {n a b : ℕ} (ha : 0 < a) (h : a ≤ a.gcd b * n) :
    a / a.gcd b ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left b ha)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.mul_comm]

private theorem nonzeroResidue {n p : ℕ} (A : Finset ℕ) (hg : A.gcd id = 1)
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a := by
  intro hpa
  have witness : ∃ b ∈ A, ¬ p ∣ b := by
    by_contra! no
    have hd : p ∣ A.gcd id := Finset.dvd_gcd no
    exact hp.not_dvd_one (hg ▸ hd)
  obtain ⟨b,hb,hpb⟩ := witness
  let g := a.gcd b
  have hpg : ¬ p ∣ g := fun h => hpb (h.trans (Nat.gcd_dvd_right a b))
  have he : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hpq : p ∣ a / g := (hp.dvd_mul.mp (he.symm ▸ hpa)).resolve_right hpg
  have hqpos : 0 < a/g := Nat.div_pos (Nat.gcd_le_left b (pos a ha))
    (Nat.gcd_pos_of_pos_left b (pos a ha))
  exact (not_le_of_gt hnp) ((Nat.le_of_dvd hqpos hpq).trans (reduced_le (pos a ha) (bounds a ha b hb)))

private theorem normalizeResidue {n p a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hpa : ¬ p ∣ a)
    (hab : a ≤ a.gcd b * n) (hba : b ≤ b.gcd a * n) :
    let g := a.gcd b
    a / g ≤ n ∧ b / g ≤ n ∧
    (a : ZMod p) = (a / g : ℕ) * (g : ZMod p) ∧
    (b : ZMod p) = (b / g : ℕ) * (g : ZMod p) ∧
    (g : ZMod p) ≠ 0 := by
  dsimp
  refine ⟨reduced_le ha hab, by rw [Nat.gcd_comm a b]; exact reduced_le hb hba, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  · simpa only [Nat.cast_mul] using congrArg (fun t : ℕ => (t : ZMod p)) (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  · rw [ZMod.natCast_eq_zero_iff]
    exact fun hd => hpa (hd.trans (Nat.gcd_dvd_left a b))

private theorem residuesInj {n p : ℕ} (A : Finset ℕ) (hg : A.gcd id = 1)
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) :
    Set.InjOn (fun a => a % p) ↑A := by
  let : Fact p.Prime := ⟨hp⟩
  intro a ha b hb he
  obtain ⟨hqa,hqb,hcasta,hcastb,hg0⟩ :=
    normalizeResidue (pos a ha) (pos b hb)
      (nonzeroResidue A hg pos bounds hp hnp a ha) (bounds a ha b hb) (bounds b hb a ha)
  have hc := (ZMod.natCast_eq_natCast_iff' a b p).mpr he
  rw [hcasta,hcastb] at hc
  have hqcast := mul_right_cancel₀ hg0 hc
  have ha' := ZMod.val_natCast_of_lt (hqa.trans_lt hnp)
  have hb' := ZMod.val_natCast_of_lt (hqb.trans_lt hnp)
  have hq : a / a.gcd b = b / a.gcd b := ha'.symm.trans ((congrArg ZMod.val hqcast).trans hb')
  rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b), hq, Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]

private theorem complementary {n p a b : ℕ} (hp : p.Prime) (hnp : n < p)
    (ha : 0 < a) (hb : 0 < b) (hpa : ¬ p ∣ a)
    (hab : a ≤ a.gcd b * n) (hba : b ≤ b.gcd a * n)
    (hsum : a % p + b % p = p) : a+b = p*(a.gcd b) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hqa,hqb,hcasta,hcastb,hg0⟩ := normalizeResidue ha hb hpa hab hba
  have hmod : (a : ZMod p) + (b : ZMod p) = 0 := by
    rw [← ZMod.natCast_mod a p, ← ZMod.natCast_mod b p, ← Nat.cast_add, hsum, ZMod.natCast_self]
  rw [hcasta,hcastb,← add_mul] at hmod
  have hqcast := (mul_eq_zero.mp hmod).resolve_right hg0
  have hdiv : p ∣ a / a.gcd b + b / a.gcd b := by
    rwa [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hqcast
  have hpos : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_left b ha) (Nat.gcd_pos_of_pos_left b ha)
  obtain ⟨k,hk⟩ := hdiv
  have hk1 : k = 1 := by
    have hkp : 0 < k := by
      by_contra! hz
      have hzero : a / a.gcd b + b / a.gcd b = 0 := by
        simpa only [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] using hk
      exact (Nat.ne_of_gt hpos) (Nat.eq_zero_of_add_eq_zero_right hzero)
    by_contra hk1
    have hk2 : 2 ≤ k := by omega
    have hc := Nat.mul_le_mul_left p hk2
    omega
  rw [hk1,mul_one] at hk
  calc
    a+b = (a / a.gcd b + b / a.gcd b)*(a.gcd b) := by
      rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
        Nat.div_mul_cancel (Nat.gcd_dvd_right a b)]
    _ = _ := by rw [hk]

theorem complementCount {n p : ℕ} (A : Finset ℕ) (size : A.card = n)
    (hg : A.gcd id = 1) (pos : ∀ a ∈ A, 0 < a)
    (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hp : p.Prime) (hnp : n < p) :
    n-p/2 ≤ ((A ×ˢ A).filter (fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))).card := by
  classical
  let rs := A.image (· % p)
  let small := rs.filter (· ≤ p/2)
  let large := rs.filter (fun r => ¬ r ≤ p/2)
  let flip := large.image (p - ·)
  let paired := small ∩ flip
  have residuePos (r : ℕ) (hr : r ∈ rs) : 0 < r := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hr
    have ht := nonzeroResidue A hg pos bounds hp hnp a ha
    omega
  have residueLt (r : ℕ) (hr : r ∈ rs) : r < p := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ hp.pos
  have hrs : rs.card = n := (Finset.card_image_of_injOn (residuesInj A hg pos bounds hp hnp)).trans size
  have hf : flip.card = large.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have hlt := residueLt _ (Finset.mem_filter.mp ha).1
    have hlt' := residueLt _ (Finset.mem_filter.mp hb).1
    change p-a = p-b at he
    omega
  have hsum : small.card + flip.card = n := by
    rw [hf, ← hrs]
    exact Finset.card_filter_add_card_filter_not _
  have hunion : (small ∪ flip).card ≤ p/2 := by
    have hs : small ∪ flip ⊆ Finset.Icc 1 (p/2) := by
      intro r hr
      rcases Finset.mem_union.mp hr with hl | hh
      · obtain ⟨hr', hrle⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_Icc.mpr ⟨residuePos _ hr', hrle⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hh
        obtain ⟨hu', hule⟩ := Finset.mem_filter.mp hu
        have huLt := residueLt _ hu'
        apply Finset.mem_Icc.mpr
        omega
    simpa using Finset.card_le_card hs
  have pairedCount : n-p/2 ≤ paired.card := by
    have h := Finset.card_union_add_card_inter small flip
    change _ + paired.card = _ at h
    omega
  have pairExist (r : ℕ) (hr : r ∈ paired) :
      ∃ a ∈ A, ∃ b ∈ A, a % p = r ∧ b % p = p-r ∧ a % p < b % p := by
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp hr
    obtain ⟨hrs0,hrle⟩ := Finset.mem_filter.mp hx
    obtain ⟨s,hs,hsflip⟩ := Finset.mem_image.mp hy
    obtain ⟨hrs1,hsnle⟩ := Finset.mem_filter.mp hs
    obtain ⟨a,ha,har⟩ := Finset.mem_image.mp hrs0
    obtain ⟨b,hb,hbr⟩ := Finset.mem_image.mp hrs1
    have hlt := residueLt _ hrs1
    exact ⟨a,ha,b,hb,har, by omega, by omega⟩
  have sorted (r : ℕ) (hr : r ∈ paired) :
      ∃ z ∈ (A ×ˢ A).filter (fun z : ℕ × ℕ =>
        z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2)),
      min (z.1 % p) (z.2 % p) = r := by
    obtain ⟨a,ha,b,hb,hra,hrb,hab⟩ := pairExist r hr
    have hrl := residueLt _ (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1
    have hs : a%p+b%p=p := by omega
    have h := complementary hp hnp (pos a ha) (pos b hb)
      (nonzeroResidue A hg pos bounds hp hnp a ha) (bounds a ha b hb) (bounds b hb a ha) hs
    by_cases hab' : a < b
    · exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab',h⟩,
        (min_eq_left hab.le).trans hra⟩
    · have hba : b < a := by
        by_contra! hh
        have he : a=b := by omega
        simp [he] at hab
      exact ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hba,
        by simpa only [Nat.gcd_comm b a, Nat.add_comm b a] using h⟩,
        (min_eq_right hab.le).trans hra⟩
  let pick (r : ℕ) : ℕ × ℕ := if hr : r ∈ paired then Classical.choose (sorted r hr) else (0,0)
  apply pairedCount.trans
  apply Finset.card_le_card_of_injOn pick
  · intro r hr
    have hr' : r ∈ paired := hr
    apply Finset.mem_coe.mpr
    simpa only [pick, dif_pos hr'] using (Classical.choose_spec (sorted r hr')).1
  · intro r hr s hs he
    have hr' : r ∈ paired := hr
    have hs' : s ∈ paired := hs
    simp only [pick, dif_pos hr', dif_pos hs'] at he
    have h1 := (Classical.choose_spec (sorted r hr')).2
    have h2 := (Classical.choose_spec (sorted s hs')).2
    exact h1.symm.trans (he ▸ h2)

theorem duplicateCount {n p : ℕ} (A : Finset ℕ) (size : A.card = n)
    (hg : A.gcd id = 1) (pos : ∀ a ∈ A, 0 < a)
    (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hn : 10 ≤ n) (hp : p.Prime) (hnp : n < p) (hpmax : p ≤ 2*n)
    (smooth : ∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2*q ≤ n) :
    let pairs := (A ×ˢ A).filter (fun z : ℕ × ℕ =>
      z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))
    ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).card ≤
      pairs.card - (pairs.image (fun z => z.2 / (z.1.gcd z.2))).card := by
  classical
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two (by omega)
  let pairs := (A ×ˢ A).filter (fun z : ℕ × ℕ =>
    z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))
  let idx (z : ℕ × ℕ) := z.2 / z.1.gcd z.2
  let occupied := pairs.image idx
  let slots := Finset.Ioc (p/2) n
  let primes := (Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime
  let orient (q : ℕ) := max q (p-q)
  let blocked := primes.image orient
  have pairCount : n-p/2 ≤ pairs.card := complementCount A size hg pos bounds hp hnp
  have slotData {z : ℕ × ℕ} (hz : z ∈ pairs) :
      idx z ∈ slots ∧
      (∀ q : ℕ, q.Prime → n < 2*q → q ≠ idx z ∧ q ≠ p-idx z) := by
    rcases z with ⟨a,b⟩
    obtain ⟨hh,hab,hpair⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hh
    let d := a.gcd b
    have hd : 0 < d := Nat.gcd_pos_of_pos_left b (pos a ha)
    have hda : a / d * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hdb : b / d * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
    have hqsum : a / d + b / d = p := by
      apply Nat.eq_of_mul_eq_mul_right hd
      rw [add_mul,hda,hdb]
      exact hpair
    have hqlt : a / d < b / d := by
      have he : (a / d) * d < (b / d) * d := by simpa only [hda,hdb] using hab
      exact Nat.lt_of_mul_lt_mul_right he
    have hqb : b / d ≤ n := by
      apply Nat.le_of_mul_le_mul_right _ hd
      rw [hdb, Nat.mul_comm n d]
      simpa only [d, Nat.gcd_comm a b] using bounds b hb a ha
    change b / d ∈ slots ∧ _
    refine ⟨Finset.mem_Ioc.mpr ⟨by omega,hqb⟩, ?_⟩
    intro q hq hlarge
    change q ≠ b/d ∧ q ≠ p-b/d
    constructor
    · rintro rfl
      have stop := smooth b hb _ hq (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b))
      omega
    · intro he
      have hq' : q = a/d := by omega
      have hdiv : q ∣ a := hq' ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)
      have stop := smooth a ha q hq hdiv
      omega
  have occupySub : occupied ⊆ slots := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (slotData hz).1
  have blockSub : blocked ⊆ slots := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    change max q (p-q) ∈ slots
    apply Finset.mem_Ioc.mpr
    omega
  have primeInj : Set.InjOn orient ↑primes := by
    intro q hq r hr he
    obtain ⟨hqI,hqpr⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrI,hrpr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hqI
    obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp hrI
    obtain ⟨u,hu⟩ := hqpr.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hrpr.odd_of_ne_two (by omega)
    change max q (p-q) = max r (p-r) at he
    omega
  have blockCount : blocked.card = primes.card := Finset.card_image_of_injOn primeInj
  have disjoint : Disjoint occupied blocked := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hy
    obtain ⟨hqI,hqprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hqI
    have hqbig : n < 2*q := by omega
    obtain ⟨hlarge,hsmall⟩ := (slotData hz).2 q hqprime hqbig
    change max q (p-q) = idx z at he
    by_cases ho : q ≤ p-q
    · apply hsmall
      rw [← he, max_eq_right ho]
      omega
    · apply hlarge
      rw [← he, max_eq_left (by omega)]
  have unionSub : occupied ∪ blocked ⊆ slots := Finset.union_subset occupySub blockSub
  have room := Finset.card_le_card unionSub
  have hslots : slots.card = n-p/2 := by simp [slots, Nat.card_Ioc]
  rw [Finset.card_union_of_disjoint disjoint, blockCount, hslots] at room
  change primes.card ≤ pairs.card - occupied.card
  omega

theorem repeatSum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (domain : Finset β) (fits : s.image f ⊆ domain) (cap : β → ℕ)
    (bounded : ∀ q ∈ domain, (s.filter (fun a => f a = q)).card ≤ cap q) :
    s.card - (s.image f).card ≤ ∑ q ∈ domain, (cap q - 1) := by
  classical
  have mass := Finset.card_eq_sum_card_image f s
  have unit (q : β) (hq : q ∈ s.image f) :
      1 ≤ (s.filter (fun a => f a = q)).card := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hq
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,he⟩⟩
  rw [mass, Finset.card_eq_sum_ones (s.image f), ← Finset.sum_tsub_distrib _ unit]
  apply le_trans _ (Finset.sum_le_sum_of_subset fits)
  exact Finset.sum_le_sum (fun q hq => Nat.sub_le_sub_right (bounded q (fits hq)) 1)

theorem pairIndexData {A : Finset ℕ} {n p : ℕ} {z : ℕ × ℕ}
    (pos : ∀ a ∈ A, 0 < a) (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n)
    (hz : z ∈ (A ×ˢ A).filter (fun w : ℕ × ℕ =>
      w.1 < w.2 ∧ w.1+w.2 = p*(w.1.gcd w.2))) :
    let d := z.1.gcd z.2
    let a := z.2/d
    0 < d ∧ z.2 = a*d ∧ z.1 = (p-a)*d ∧ p/2 < a ∧ a ≤ n := by
  rcases z with ⟨s,t⟩
  obtain ⟨hmem,hst,hpair⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs,ht⟩ := Finset.mem_product.mp hmem
  let d := s.gcd t
  let a := t/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left t (pos s hs)
  have hds : (s/d)*d = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have hdt : a*d = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have sums : s/d+a = p := by
    apply Nat.eq_of_mul_eq_mul_right hd
    rw [add_mul,hds,hdt]
    exact hpair
  have diff : s/d < a := by
    have aux : (s/d)*d < a*d := by simpa only [hds,hdt] using hst
    exact Nat.lt_of_mul_lt_mul_right aux
  have hi : a ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [hdt,Nat.mul_comm n d]
    simpa only [d, Nat.gcd_comm s t] using bounds t ht s hs
  have small : s/d = p-a := by rw [← sums, Nat.add_sub_cancel]
  change 0 < d ∧ t = a*d ∧ s = (p-a)*d ∧ p/2 < a ∧ a ≤ n
  exact ⟨hd,hdt.symm,by rw [← small,hds],by omega,hi⟩

theorem pairCoprime {n p a : ℕ} (hp : p.Prime) (hnp : n < p)
    (ha : a ∈ Finset.Icc ((p+1)/2) n) : a.Coprime (p-a) := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp ha
  have hpos : 0 < a := by have := hp.two_le; omega
  have he : a+(p-a) = p := by omega
  have hd : a.gcd (p-a) ∣ p := by
    have aux : a.gcd (p-a) ∣ a+(p-a) := Nat.dvd_add (Nat.gcd_dvd_left a _) (Nat.gcd_dvd_right a _)
    exact (congrArg (fun q => a.gcd (p-a) ∣ q) he).mp aux
  rcases hp.eq_one_or_self_of_dvd _ hd with one | all
  · exact one
  · have hg := Nat.gcd_le_left (p-a) hpos
    omega


-- Adapted from @retiredrats, including the cross factors from @justusklocke-cloud.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7af793238859139a38a3d47765b078e060a7c1bc/reductions/Erdos402.erdos_402.variants.equality.R1.H2.R1.lean (via LTS Wiki)
private lemma gcd_exp' {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
    (x.gcd y).factorization p = min (x.factorization p) (y.factorization p) := by
  rw [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply]

theorem crossed_gcd_of_divisors {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (cop : a.Coprime b) (dx : x ∣ a*b) (dy : y ∣ a*b) :
    (a*x).gcd (b*y) = y.gcd a * x.gcd b := by
  have hab := Nat.mul_pos ha hb
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hx)).ne' (by positivity)
  intro p
  have lx := (Nat.factorization_le_iff_dvd hx.ne' hab.ne').mpr dx p
  have ly := (Nat.factorization_le_iff_dvd hy.ne' hab.ne').mpr dy p
  have sep : min (a.factorization p) (b.factorization p) = 0 := by
    rw [← gcd_exp' ha hb, cop.gcd_eq_one]; simp
  simp (disch := positivity) only [gcd_exp', Nat.factorization_mul, Finsupp.add_apply] at lx ly ⊢
  omega


namespace SplitFactors

private theorem gcd_exponent {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℕ) :
    (a.gcd b).factorization q = min (a.factorization q) (b.factorization q) := by
  rw [Nat.factorization_gcd ha hb, Finsupp.inf_apply]

/-- With the two row-wise coprimality conditions, a common prime factor of
the crossed products must come from one of the two crossed pairs. -/
theorem cross_gcd {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) :
    (a * u).gcd (b * v) = v.gcd a * u.gcd b := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos ha hu)).ne'
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left a hv) (Nat.gcd_pos_of_pos_left b hu)).ne'
  intro q
  have hAB : min (a.factorization q) (b.factorization q) = 0 := by
    rw [← gcd_exponent ha.ne' hb.ne', hab.gcd_eq_one]
    simp
  have hUV : min (u.factorization q) (v.factorization q) = 0 := by
    rw [← gcd_exponent hu.ne' hv.ne', huv.gcd_eq_one]
    simp
  rw [gcd_exponent (Nat.mul_pos ha hu).ne' (Nat.mul_pos hb hv).ne',
    Nat.factorization_mul ha.ne' hu.ne', Nat.factorization_mul hb.ne' hv.ne',
    Nat.factorization_mul (Nat.gcd_pos_of_pos_left a hv).ne'
      (Nat.gcd_pos_of_pos_left b hu).ne']
  simp only [Finsupp.add_apply, gcd_exponent hv.ne' ha.ne', gcd_exponent hu.ne' hb.ne']
  omega

private theorem crossed_component_bounds {a b n u v X Y Z X' Y' Z' : ℕ}
    (hU : u = X * Y * Z) (hV : v = X' * Y' * Z') (hY : 0 < Y) (hX' : 0 < X')
    (hG : (a * u).gcd (b * v) = X' * Y)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n) :
    a * X * Z ≤ n * X' ∧ b * Y' * Z' ≤ n * Y := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hY
    calc
      a * X * Z * Y = a * u := by rw [hU]; ac_rfl
      _ ≤ (a * u).gcd (b * v) * n := h.1
      _ = n * X' * Y := by rw [hG]; ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hX'
    calc
      b * Y' * Z' * X' = b * v := by rw [hV]; ac_rfl
      _ ≤ (a * u).gcd (b * v) * n := h.2
      _ = n * Y * X' := by rw [hG]; ac_rfl

/-- Lemma 2.3 in integral form. The quotient factors left after taking the
two gcds must be 1, since their product costs more than the squared budget
as soon as it reaches 2. -/
theorem coprime_pair_factors {a b n u v : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hab : a.Coprime b) (huv : u.Coprime v) (hlarge : n ^ 2 < 2 * a ^ 2)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n)
    (h' : a * v ≤ (a * v).gcd (b * u) * n ∧
      b * u ≤ (a * v).gcd (b * u) * n) :
    u = u.gcd a * u.gcd b ∧ v = v.gcd a * v.gcd b ∧
    a * u.gcd a ≤ n * v.gcd a ∧ a * v.gcd a ≤ n * u.gcd a ∧
    b * u.gcd b ≤ n * v.gcd b ∧ b * v.gcd b ≤ n * u.gcd b := by
  let X := u.gcd a
  let Y := u.gcd b
  let X' := v.gcd a
  let Y' := v.gcd b
  have hX : 0 < X := Nat.gcd_pos_of_pos_left _ hu
  have hY : 0 < Y := Nat.gcd_pos_of_pos_left _ hu
  have hX' : 0 < X' := Nat.gcd_pos_of_pos_left _ hv
  have hY' : 0 < Y' := Nat.gcd_pos_of_pos_left _ hv
  obtain ⟨Z, hU⟩ : X * Y ∣ u :=
    (hab.gcd_both u u).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left u a) (Nat.gcd_dvd_left u b)
  obtain ⟨Z', hV⟩ : X' * Y' ∣ v :=
    (hab.gcd_both v v).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left v a) (Nat.gcd_dvd_left v b)
  have hZ : 0 < Z := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hU, he, Nat.mul_zero] at hu
    omega
  have hZ' : 0 < Z' := by
    by_contra! h0
    have he := Nat.eq_zero_of_le_zero h0
    rw [hV, he, Nat.mul_zero] at hv
    omega
  obtain ⟨hAX, hBY'⟩ := crossed_component_bounds hU hV hY hX' (cross_gcd ha hb hu hv hab huv) h
  obtain ⟨hAX', hBY⟩ := crossed_component_bounds hV hU hY' hX (cross_gcd ha hb hv hu hab huv.symm) h'
  have hCost : a ^ 2 * (Z * Z') ≤ n ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hX hX')
    calc
      a ^ 2 * (Z * Z') * (X * X') = (a * X * Z) * (a * X' * Z') := by ring
      _ ≤ (n * X') * (n * X) := Nat.mul_le_mul hAX hAX'
      _ = n ^ 2 * (X * X') := by ring
  have hProduct : Z * Z' = 1 := by
    have hpos := Nat.mul_pos hZ hZ'
    by_contra hne
    have htwo : 2 ≤ Z * Z' := by omega
    have hmul := Nat.mul_le_mul_left (a ^ 2) htwo
    have hh : 2 * a ^ 2 ≤ n ^ 2 := (by simpa [Nat.mul_comm] using hmul.trans hCost)
    omega
  have hZOne : Z = 1 := Nat.dvd_one.mp ⟨Z', hProduct.symm⟩
  have hZ'One : Z' = 1 := Nat.dvd_one.mp ⟨Z, by simpa [Nat.mul_comm] using hProduct.symm⟩
  subst Z
  subst Z'
  simp only [Nat.mul_one] at hU hV hAX hAX' hBY hBY'
  exact ⟨hU, hV, hAX, hAX', hBY, hBY'⟩

theorem crossed_div {a b n u v g : ℕ} (hg : 0 < g) (hgu : g ∣ u) (hgv : g ∣ v)
    (h : a * u ≤ (a * u).gcd (b * v) * n ∧
      b * v ≤ (a * u).gcd (b * v) * n) :
    a * (u / g) ≤ (a * (u / g)).gcd (b * (v / g)) * n ∧
      b * (v / g) ≤ (a * (u / g)).gcd (b * (v / g)) * n := by
  let x := u / g
  let y := v / g
  have hU : x * g = u := Nat.div_mul_cancel hgu
  have hV : y * g = v := Nat.div_mul_cancel hgv
  have hAX : a * u = (a * x) * g := by rw [Nat.mul_assoc, hU]
  have hBY : b * v = (b * y) * g := by rw [Nat.mul_assoc, hV]
  rw [hAX, hBY, Nat.gcd_mul_right] at h
  exact ⟨Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm] using h.1) hg,
    Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm] using h.2) hg⟩


end SplitFactors

theorem multiplier_dvd_common_scale {S : Finset ℕ} {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (close : n^2 < 2*a^2) (pos : ∀ t ∈ S, 0 < t)
    (cross : ∀ x ∈ S, ∀ y ∈ S, a*x ≤ (a*x).gcd (b*y)*n ∧ b*y ≤ (a*x).gcd (b*y)*n) :
    ∀ t ∈ S, t ∣ (a*b)*S.gcd id := by
  intro t ht
  have h : t ∣ S.gcd (fun y => (a*b)*id y) := by
    apply Finset.dvd_gcd
    intro y hy
    let g := t.gcd y
    have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (pos t ht)
    have dt : g ∣ t := Nat.gcd_dvd_left ..
    have dy : g ∣ y := Nat.gcd_dvd_right ..
    have xt := Nat.div_pos (Nat.le_of_dvd (pos t ht) dt) gp
    have yt := Nat.div_pos (Nat.le_of_dvd (pos y hy) dy) gp
    have H := SplitFactors.coprime_pair_factors ha hb xt yt hab (Nat.coprime_div_gcd_div_gcd gp) close
      (SplitFactors.crossed_div gp dt dy (cross t ht y hy))
      (SplitFactors.crossed_div gp dy dt (cross y hy t ht))
    have d : t/g ∣ a*b := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mp H.1.symm
    simpa only [Nat.div_mul_cancel dt,id_eq] using Nat.mul_dvd_mul d dy
  simpa only [Finset.gcd_mul_left,normalize_eq] using h

/-- All projections fit the interval starting at the smallest projection. -/
theorem projectedCard {n m : ℕ} (S : Finset ℕ) (hm : 0 < m)
    (hd : ∀ x ∈ S, x ∣ m) (h : ∀ x ∈ S, ∀ y ∈ S, m*y ≤ n*x) :
    S.card ≤ m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card) := by
  by_cases hs : S.Nonempty
  · let x := S.min' hs
    have hx : x ∈ S := S.min'_mem hs
    have hd' (y) (hy : y ∈ S) : y ∈ m.divisors :=
      Nat.mem_divisors.mpr ⟨hd y hy,hm.ne'⟩
    have sub : S ⊆ m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hd' y hy, S.min'_le y hy, h x hx y hy⟩
    exact (Finset.card_le_card sub).trans (Finset.le_sup
      (f := fun t => (m.divisors.filter (fun y => t ≤ y ∧ m*y ≤ n*t)).card) (hd' x hx))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Retain both exact cluster sizes. The second factor may be much
smaller than the first and we need no lower bound on b beyond positivity. -/
theorem twoSided {n a b : ℕ} (S : Finset ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (close : n^2 < 2*a^2) (pos : ∀ t ∈ S, 0 < t)
    (cross : ∀ x ∈ S, ∀ y ∈ S, a*x ≤ (a*x).gcd (b*y)*n ∧ b*y ≤ (a*x).gcd (b*y)*n) :
    let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
    S.card ≤ U a * U b := by
  intro U
  classical
  by_cases hs : S.Nonempty
  · let g := S.gcd id
    let T := S.image (· / g)
    have dvd (t) (ht : t ∈ S) : g ∣ t := Finset.gcd_dvd ht
    have gp : 0 < g := by
      obtain ⟨t,ht⟩ := hs
      exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨t,ht,(pos t ht).ne'⟩)
    have recover (t) (ht : t ∈ S) : g*(t/g)=t := Nat.mul_div_cancel' (dvd t ht)
    have liftMem (u) (hu : u ∈ T) : g*u ∈ S := by
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
      rwa [recover t ht]
    have positive (u) (hu : u ∈ T) : 0 < u := Nat.pos_of_ne_zero
      (fun hz => by have := pos _ (liftMem u hu); simp_all)
    have divAB (u) (hu : u ∈ T) : u ∣ a*b := by
      have d := multiplier_dvd_common_scale ha hb hab close pos cross _ (liftMem u hu)
      change g*u ∣ (a*b)*g at d
      rw [Nat.mul_comm (a*b) g] at d
      exact Nat.dvd_of_mul_dvd_mul_left gp d
    have proj (u) (hu : u ∈ T) := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr (divAB u hu)
    have bounds (u) (hu : u ∈ T) (v) (hv : v ∈ T) :
        a*(u.gcd a) ≤ n*(v.gcd a) ∧ b*(v.gcd b) ≤ n*(u.gcd b) := by
      have h := cross _ (liftMem u hu) _ (liftMem v hv)
      rw [Nat.mul_left_comm a g u, Nat.mul_left_comm b g v, Nat.gcd_mul_left, Nat.mul_assoc] at h
      obtain ⟨h₁,h₂⟩ := h
      have k₁ := Nat.le_of_mul_le_mul_left h₁ gp
      have k₂ := Nat.le_of_mul_le_mul_left h₂ gp
      rw [crossed_gcd_of_divisors ha hb (positive u hu) (positive v hv) hab (divAB u hu) (divAB v hv)] at k₁ k₂
      constructor
      · refine Nat.le_of_mul_le_mul_right (c := u.gcd b) ?_ (Nat.gcd_pos_of_pos_left _ (positive u hu))
        calc
          a*u.gcd a*u.gcd b = a*u := by rw [Nat.mul_assoc,proj u hu]
          _ ≤ _ := k₁
          _ = _ := by ring
      · refine Nat.le_of_mul_le_mul_right (c := v.gcd a) ?_ (Nat.gcd_pos_of_pos_left _ (positive v hv))
        calc
          b*v.gcd b*v.gcd a = b*v := by rw [Nat.mul_assoc, Nat.mul_comm (v.gcd b),proj v hv]
          _ ≤ _ := k₂
          _ = _ := by ring
    let X := T.image (fun u => u.gcd a)
    let Y := T.image (fun u => u.gcd b)
    have cx : X.card ≤ U a := by
      apply projectedCard X ha
      · rintro _ hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact Nat.gcd_dvd_right ..
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact (bounds v hv u hu).1
    have cy : Y.card ≤ U b := by
      apply projectedCard Y hb
      · rintro _ hx; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx; exact Nat.gcd_dvd_right ..
      · rintro _ hx _ hy; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
        exact (bounds u hu v hv).2
    calc
      S.card = T.card := (Finset.card_image_of_injOn (by
        intro u hu v hv h
        change u/g=v/g at h
        rw [← recover u hu, ← recover v hv, h])).symm
      _ ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn (fun u : ℕ => (u.gcd a,u.gcd b))
        (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu,Finset.mem_image_of_mem _ hu⟩)
        (by
          intro u hu v hv h
          exact (proj u hu).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*z.2) h).trans (proj v hv)))
      _ = _ := Finset.card_product X Y
      _ ≤ _ := Nat.mul_le_mul cx cy
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem clusterWidth {n d k u v : ℕ} (hn : 0 < n) (hk : 0 < k) (hlt : v < u)
    (hlo : n ≤ k*u*v + d) (hhi : k*u*u ≤ n) :
    let s := (n / k).sqrt
    let r := (d^2 / (n*k)).sqrt
    k ≤ d^2/n ∧ u ∈ Finset.Ico (s+1-r) (s+1) ∧ v ∈ Finset.Ico (s-r) s := by
  intro s r
  have us : u ≤ s := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hk).mpr (by
    calc
      u*u*k = k*u*u := by ring
      _ ≤ _ := hhi))
  have vs : v < s := lt_of_lt_of_le hlt us
  have sq : s*s*k ≤ n := (Nat.le_div_iff_mul_le hk).mp (Nat.sqrt_le _)
  have dist : n*(s-v) ≤ d*s := by
    have h : n*s ≤ n*v+d*s := calc
      n*s ≤ (k*u*v+d)*s := Nat.mul_le_mul_right _ hlo
      _ ≤ (k*s*v+d)*s := by gcongr
      _ = s*s*k*v+d*s := by ring
      _ ≤ n*v+d*s := by gcongr
    rw [Nat.mul_sub]
    omega
  have rr : s-v ≤ r := by
    refine Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.mul_pos hn hk)).mpr ?_)
    apply Nat.le_of_mul_le_mul_right _ hn
    calc
      (s-v)*(s-v)*(n*k)*n = (n*(s-v))^2*k := by ring
      _ ≤ (d*s)^2*k := by gcongr
      _ = d^2*(s*s*k) := by ring
      _ ≤ d^2*n := by gcongr
  have hr : 1 ≤ d^2/(n*k) := by have := Nat.sqrt_le_self (d^2/(n*k)); omega
  have h := (Nat.le_div_iff_mul_le (Nat.mul_pos hn hk)).mp hr
  refine ⟨(Nat.le_div_iff_mul_le hn).mpr ?_, Finset.mem_Ico.mpr ⟨?_,?_⟩,
    Finset.mem_Ico.mpr ⟨?_,vs⟩⟩
  · simpa only [one_mul, Nat.mul_comm n k] using h
  all_goals omega

theorem sumClusters {n d : ℕ} (hn : 0 < n) (T : Finset ℕ)
    (rangeT : ∀ m ∈ T, 0 < m ∧ m ≤ n ∧ n ≤ m+d) :
    let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
    (∑ m ∈ T, (U m - 1)) ≤ ∑ k ∈ Finset.Icc 1 (d^2/n), d^2/(n*k) := by
  intro U
  let K := Finset.Icc 1 (d^2/n)
  let s (k : ℕ) := (n/k).sqrt
  let r (k : ℕ) := (d^2/(n*k)).sqrt
  let box (k : ℕ) := ({k} : Finset ℕ) ×ˢ
    (Finset.Ico (s k+1-r k) (s k+1) ×ˢ Finset.Ico (s k-r k) (s k))
  let D := K.biUnion box
  let prod (z : ℕ × ℕ × ℕ) := z.1*z.2.1*z.2.2
  have one (m : ℕ) (hm : m ∈ T) : U m - 1 ≤ (D.filter (fun z => prod z = m)).card := by
    obtain ⟨mp,mn,nd⟩ := rangeT m hm
    apply Nat.sub_le_iff_le_add.mpr
    apply Finset.sup_le
    intro x hx
    let C := m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)
    have xd := (Nat.mem_divisors.mp hx).1
    have xp := Nat.pos_of_dvd_of_pos xd mp
    have xc : x ∈ C := Finset.mem_filter.mpr ⟨hx,le_rfl,Nat.mul_le_mul_right x mn⟩
    let g (y : ℕ) := y.gcd x
    let u (y : ℕ) := y / g y
    let v (y : ℕ) := x / g y
    let f (y : ℕ) := (m/(u y*v y),u y,v y)
    have recover (y : ℕ) : v y * g y = x := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have recu (y : ℕ) : u y * g y = y := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have gp (y : ℕ) : 0 < g y := Nat.gcd_pos_of_pos_right _ xp
    have vp (y : ℕ) : 0 < v y := Nat.pos_of_ne_zero (fun h => by
      have := recover y; rw [h,zero_mul] at this; omega)
    apply Nat.sub_le_iff_le_add.mp
    change C.card - 1 ≤ _
    rw [← Finset.card_erase_of_mem xc]
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hy
      obtain ⟨hdy,hxy,hclose⟩ := Finset.mem_filter.mp hmem
      have yd := (Nat.mem_divisors.mp hdy).1
      have uv : v y < u y := by
        by_contra! h
        have := Nat.mul_le_mul_right (g y) h
        rw [recu,recover] at this
        omega
      have cop : (u y).Coprime (v y) := Nat.coprime_div_gcd_div_gcd (gp y)
      have hd := cop.mul_dvd_of_dvd_of_dvd
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left y x)).trans yd)
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right y x)).trans xd)
      let k := m/(u y*v y)
      have km : k*u y*v y = m := by rw [Nat.mul_assoc]; exact Nat.div_mul_cancel hd
      have kp : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul,zero_mul] at km; omega)
      have sq : k*u y*u y ≤ n := by
        apply Nat.le_of_mul_le_mul_right _ xp
        calc
          k*u y*u y*x = k*u y*u y*(v y*g y) := by rw [recover]
          _ = k*u y*v y*(u y*g y) := by ring
          _ = m*y := by rw [km,recu]
          _ ≤ _ := hclose
      obtain ⟨bound,bu,bv⟩ := clusterWidth (d:=d) hn kp uv (by rw [km]; exact nd) sq
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k,Finset.mem_Icc.mpr ⟨kp,bound⟩,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self k,Finset.mem_product.mpr ⟨bu,bv⟩⟩⟩,km⟩
    · intro y _ z _ he
      have hu : u y = u z := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
      have hv : v y = v z := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he
      have hgz : g y = g z := Nat.eq_of_mul_eq_mul_left (vp y) (by rw [recover, hv, recover])
      rw [← recu y, ← recu z, hu,hgz]
  calc
    _ ≤ ∑ m ∈ T, (D.filter (fun z => prod z = m)).card := Finset.sum_le_sum one
    _ = (D.filter (fun z => prod z ∈ T)).card := Finset.sum_card_fiberwise_eq_card_filter D T prod
    _ ≤ D.card := Finset.card_filter_le ..
    _ ≤ ∑ k ∈ K, (box k).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      simp only [box,Finset.card_product,Finset.card_singleton,Nat.card_Ico,one_mul]
      exact (Nat.mul_le_mul (show s k+1-(s k+1-r k) ≤ r k by omega)
        (show s k-(s k-r k) ≤ r k by omega)).trans (Nat.sqrt_le _)

theorem pairedCost {n p : ℕ} (hn : 0 < n) (hp : n < p) (oddp : Odd p) :
    let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
    let d := 2*n-p
    let F := ∑ k ∈ Finset.Icc 1 (d^2/n), d^2/(n*k)
    4 * (∑ a ∈ Finset.Icc ((p+1)/2) n, (U a * U (p-a) - 1)) ≤ 4*F + F^2 := by
  intro U d F
  let I := Finset.Icc ((p+1)/2) n
  let J := I.image (fun a => p-a)
  let X (a : ℕ) := U a - 1
  let Y (a : ℕ) := X (p-a)
  let A := ∑ a ∈ I, X a
  let B := ∑ a ∈ I, Y a
  obtain ⟨z,hz⟩ := oddp
  have sep : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro a ha hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_Icc.mp ha
    have := Finset.mem_Icc.mp hb
    omega
  have bound : A+B ≤ F := by
    have tot : (∑ m ∈ I ∪ J, X m) ≤ F := by
      apply sumClusters (d:=d) hn
      intro m hm
      rcases Finset.mem_union.mp hm with h|h
      · have := Finset.mem_Icc.mp h
        dsimp [d]
        omega
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        have := Finset.mem_Icc.mp ha
        dsimp [d]
        omega
    have inj : Set.InjOn (fun a : ℕ => p-a) ↑I := by
      intro a ha b hb he
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      dsimp at he
      omega
    rw [Finset.sum_union sep, show J = I.image (fun a => p-a) from rfl, Finset.sum_image inj] at tot
    exact tot
  have upper (a : ℕ) (ha : a ∈ I) :
      U a * U (p-a) - 1 ≤ X a + Y a + X a * B := by
    have small : Y a ≤ B := Finset.single_le_sum (f:=Y) (fun _ _ => Nat.zero_le _) ha
    have x : U a ≤ X a + 1 := by unfold X; omega
    have y : U (p-a) ≤ Y a + 1 := by unfold Y X; omega
    apply Nat.sub_le_iff_le_add.mpr
    calc
      _ ≤ (X a+1)*(Y a+1) := Nat.mul_le_mul x y
      _ = X a + Y a + X a * Y a + 1 := by ring
      _ ≤ _ := by gcongr
  have total : (∑ a ∈ I, (U a * U (p-a) - 1)) ≤ A+B+A*B := by
    apply (Finset.sum_le_sum upper).trans
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  calc
    _ ≤ 4*(A+B+A*B) := Nat.mul_le_mul_left _ total
    _ ≤ 4*(A+B)+(A+B)^2 := by
      have zz : 0 ≤ ((A : ℤ) - B)^2 := sq_nonneg _
      have zbound : (4 : ℤ)*((A:ℤ)+B+A*B) ≤ 4*(A+B)+(A+B:ℤ)^2 := by nlinarith
      exact_mod_cast zbound
    _ ≤ _ := by gcongr

/-- The finite prime-window inequality. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 2220000000000 →
    let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      (∀ a ∈ Finset.Icc ((p+1)/2) n, n^2 < 2*a^2) ∧
      (let Q := ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).card
       let d := 2*n-p
       let F := ∑ k ∈ Finset.Icc 1 (d^2/n), d^2/(n*k)
       (∑ a ∈ Finset.Icc ((p+1)/2) n, (U a * U (p-a) - 1)) < Q ∨ 4*F + F^2 < 4*Q)

/-- The unbounded prime-window inequality. -/
def H2 : Prop :=
  ∀ n : ℕ, 2220000000000 < n →
    let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      (∀ a ∈ Finset.Icc ((p+1)/2) n, n^2 < 2*a^2) ∧
      (let Q := ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).card
       let d := 2*n-p
       let F := ∑ k ∈ Finset.Icc 1 (d^2/n), d^2/(n*k)
       (∑ a ∈ Finset.Icc ((p+1)/2) n, (U a * U (p-a) - 1)) < Q ∨ 4*F + F^2 < 4*Q)

theorem largeFactor (small : H1) (large : H2) {n : ℕ} (hn : 10 ≤ n)
    (A : Finset ℕ) (size : A.card = n) (hg : A.gcd id = 1)
    (pos : ∀ a ∈ A, 0 < a)
    (bounds : ∀ a ∈ A, ∀ b ∈ A, a ≤ a.gcd b * n) :
    ∃ p : ℕ, p.Prime ∧ n < 2*p ∧ ∃ a ∈ A, p ∣ a := by
  classical
  by_contra! noLargePrime
  have smooth (x : ℕ) (hx : x ∈ A) (q : ℕ) (hq : q.Prime) (hd : q ∣ x) : 2*q ≤ n := by
    by_contra! hlarge
    exact noLargePrime q hq hlarge x hx hd
  let U (m : ℕ) := m.divisors.sup (fun x => (m.divisors.filter (fun y => x ≤ y ∧ m*y ≤ n*x)).card)
  have window :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
      (∀ a ∈ Finset.Icc ((p+1)/2) n, n^2 < 2*a^2) ∧
      (∑ a ∈ Finset.Icc ((p+1)/2) n, (U a * U (p-a) - 1)) <
        ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).card := by
    have alt :
      ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧
        (∀ a ∈ Finset.Icc ((p+1)/2) n, n^2 < 2*a^2) ∧
        (let Q := ((Finset.Icc (max (p-n) (n/2+1)) n).filter Nat.Prime).card
         let d := 2*n-p
         let F := ∑ k ∈ Finset.Icc 1 (d^2/n), d^2/(n*k)
         (∑ a ∈ Finset.Icc ((p+1)/2) n, (U a * U (p-a) - 1)) < Q ∨ 4*F + F^2 < 4*Q) := by
      by_cases le : n ≤ 2220000000000
      · exact small n hn le
      · exact large n (by omega)
    obtain ⟨p,hp,lo,hi,close,cost⟩ := alt
    refine ⟨p,hp,lo,hi,close,?_⟩
    rcases cost with h|h
    · exact h
    · have bd := pairedCost (by omega : 0 < n) lo (hp.odd_of_ne_two (by omega))
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt bd h)
  obtain ⟨p,hp,hpLo,hpHi,clarity,pigeon⟩ := window
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  let P := (A ×ˢ A).filter (fun z : ℕ × ℕ => z.1 < z.2 ∧ z.1+z.2 = p*(z.1.gcd z.2))
  let idx (z : ℕ × ℕ) := z.2 / z.1.gcd z.2
  let domain := Finset.Icc ((p+1)/2) n
  have fits : P.image idx ⊆ domain := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,_,hlo,hhi⟩ := pairIndexData pos bounds hz
    exact Finset.mem_Icc.mpr ⟨by change (p+1)/2 ≤ idx z; change p/2 < idx z at hlo; omega,hhi⟩
  have localCap (a : ℕ) (ha : a ∈ domain) :
      (P.filter (fun z => idx z = a)).card ≤ U a * U (p-a) := by
    let P_a := P.filter (fun z => idx z = a)
    let mult (z : ℕ × ℕ) := z.1.gcd z.2
    let M := P_a.image mult
    have receiver (z : ℕ × ℕ) (hz : z ∈ P_a) :
        0 < mult z ∧ z.2 = a*mult z ∧ z.1 = (p-a)*mult z := by
      obtain ⟨hz',he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hd,hl,hs,_,_⟩ := pairIndexData pos bounds hz'
      change idx z = a at he
      rw [← he]
      exact ⟨hd,hl,hs⟩
    have retained : M.card = P_a.card := by
      apply Finset.card_image_of_injOn
      intro z hz w hw he
      change mult z = mult w at he
      obtain ⟨_,hz2,hz1⟩ := receiver z hz
      obtain ⟨_,hw2,hw1⟩ := receiver w hw
      exact Prod.ext (by rw [hz1,hw1,he]) (by rw [hz2,hw2,he])
    have oneMultiplier (d : ℕ) (hd : d ∈ M) : 0 < d ∧ a*d ∈ A ∧ (p-a)*d ∈ A := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hpos,hz2,hz1⟩ := receiver z hz
      obtain ⟨ha1,ha2⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
      exact ⟨hpos,hz2 ▸ ha2,hz1 ▸ ha1⟩
    obtain ⟨haMin,haMax⟩ := Finset.mem_Icc.mp ha
    change P_a.card ≤ _
    rw [← retained]
    apply twoSided M (by omega) (by omega)
      (pairCoprime hp hpLo ha) (clarity a ha)
      (fun d hd => (oneMultiplier d hd).1)
    intro d hd e he
    have h1 := (oneMultiplier d hd).2.1
    have h2 := (oneMultiplier e he).2.2
    exact ⟨bounds _ h1 _ h2, by simpa only [Nat.gcd_comm] using bounds _ h2 _ h1⟩
  have lowCount := duplicateCount A size hg pos bounds hn hp hpLo hpHi.le smooth
  have highCount := repeatSum P idx domain fits (fun a => U a * U (p-a)) localCap
  exact (not_lt_of_ge (lowCount.trans highCount)) pigeon

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R2.H1 := by
  intro small large A hn h0 hg h
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hs : A.card ≤ 9
  · rcases through_nine h0 hne hg hs h with lo | hi | ex
    · exact Or.inl lo
    · exact Or.inr hi
    · have hf : A.card = 4 := by rw [ex]; decide
      omega
  have positive : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hne
  have rect (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : a ≤ a.gcd b * A.card := by
    exact_mod_cast (div_le_iff₀ positive).mp (h a ha b hb)
  have pos (x : ℕ) (hx : x ∈ A) : 0 < x := Nat.pos_of_ne_zero (fun e => h0 (e ▸ hx))
  obtain ⟨p,pr,hp,hw⟩ := largeFactor (n:=A.card) small large (by omega) A rfl hg pos rect
  rcases large_prime h0 hg hn h pr hp hw with hone | ⟨m,hm,ht⟩
  · exact Or.inl (interval_of_one h0 hone h)
  · exact Or.inr (reciprocal_of_top h0 hg hm ht h)

end OMA.R_Erdos402_erdos_402_variants_equality_R2_H1_R1
