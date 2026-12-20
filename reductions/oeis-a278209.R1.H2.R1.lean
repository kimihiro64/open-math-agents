import OMAReductions.R_oeis_a278209_R1

-- Reduction oeis-a278209.R1.H2.R1 of step oeis-a278209.R1.H2
-- Credit: @kimihiro64
-- Extends @nixhound's upstream R1 certification using Mathlib's pentagonal theorem.
namespace OMA.R_oeis_a278209_R1_H2_R1

open Nat PowerSeries Finset
open scoped PowerSeries.WithPiTopology
open PowerSeries.WithPiTopology

private noncomputable def partSeries : ℤ⟦X⟧ :=
  Nat.Partition.genFun (fun _ _ => 1)

private theorem part_coeff (n : ℕ) :
    partSeries.coeff n = (Fintype.card (Nat.Partition n) : ℤ) := by
  simp [partSeries, Nat.Partition.coeff_genFun, Finsupp.prod]

private theorem geom_mul (i : ℕ) :
    (1 + ∑' j : ℕ, (X : ℤ⟦X⟧)^((i+1)*(j+1))) * (1 - X^(i+1)) = 1 := by
  let f : ℤ⟦X⟧ := X^(i+1)
  have hf : f.constantCoeff = 0 := by simp [f]
  have hs := summable_pow_of_constantCoeff_eq_zero hf
  have he := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hf
  rw [hs.tsum_eq_zero_add] at he
  simpa only [f, pow_zero, pow_mul] using he

private theorem part_mul_pent : partSeries * pentagonalSeries ℤ = 1 := by
  have h1 := Nat.Partition.hasProd_genFun (R := ℤ) (fun _ _ => 1)
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have hp := h1.mul h2
  have he : (fun i : ℕ =>
    (1 + ∑' j : ℕ, (1 : ℤ) • (X : ℤ⟦X⟧)^((i+1)*(j+1))) * (1 - X^(i+1))) =
    fun _ : ℕ => (1 : ℤ⟦X⟧) := by
    funext i
    simpa only [one_smul] using geom_mul i
  change HasProd _ (partSeries * pentagonalSeries ℤ) at hp
  have hp2 : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧)) (partSeries * pentagonalSeries ℤ) := by
    exact hp.congr_fun (fun i => (congrFun he i).symm)
  exact hp2.unique hasProd_one


private theorem pent_bound {k : ℤ} (h : pentagonal k ≤ 377) : -15 ≤ k ∧ k ≤ 16 := by
  have hneg : 377 < pentagonal (-16 : ℤ) := by decide
  have hpos : 377 < pentagonal (17 : ℤ) := by decide
  constructor
  · by_contra! hk
    have hle := pentagonal_strictAntiOn.antitoneOn
      (show k ∈ Set.Iic (0:ℤ) by simp; omega)
      (show (-16:ℤ) ∈ Set.Iic (0:ℤ) by decide)
      (show k ≤ -16 by omega)
    omega
  · by_contra! hk
    have hle := pentagonal_strictMonoOn.monotoneOn
      (show (17:ℤ) ∈ Set.Ici (0:ℤ) by decide)
      (show k ∈ Set.Ici (0:ℤ) by simp; omega)
      (show 17 ≤ k by omega)
    omega


private def eIndex (k : ℕ) : ℤ := (k : ℤ) - 15

private theorem finite_pent_coeff (i : ℕ) (hi : i ≤ 377) :
    (pentagonalSeries ℤ).coeff i =
      ∑ k ∈ range 32, if pentagonal (eIndex k) = i then (-1:ℤ)^(eIndex k).natAbs else 0 := by
  classical
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    have hk := pent_bound hi
    let j := (k+15).toNat
    have hj : j ∈ range 32 := by simp [j]; omega
    have hE : eIndex j = k := by simp [eIndex,j]; omega
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow ℤ k, Finset.sum_eq_single j]
    · simp [hE]
    · intro x hx hne
      have he : pentagonal (eIndex x) ≠ pentagonal k := by
        intro hh
        have ho := pentagonal_injective hh
        unfold eIndex at ho hE
        exact hne (by omega)
      simp [he]
    · intro hn
      exact (hn hj).elim
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    simp [show pentagonal (eIndex k) ≠ i from fun hki => h ⟨eIndex k,hki⟩]

private def convolution (v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range 32, if pentagonal (eIndex k) ≤ n then (-1)^(eIndex k).natAbs * v (n - pentagonal (eIndex k)) else 0

private theorem part_convolution (n : ℕ) (hn : n ≤ 377) :
    convolution (fun j => (Fintype.card (Nat.Partition j) : ℤ)) n =
      if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) part_mul_pent
  rw [mul_comm partSeries, PowerSeries.coeff_mul] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (pentagonalSeries ℤ).coeff i * partSeries.coeff j) n] at h
  simp only [part_coeff, PowerSeries.coeff_one] at h
  change _ = (if n = 0 then 1 else 0) at h
  rw [← h]
  calc
    _ = ∑ k ∈ range 32, ∑ j ∈ range (n+1),
      (if pentagonal (eIndex k) = j then (-1:ℤ)^(eIndex k).natAbs else 0) *
        (Fintype.card (Nat.Partition (n-j)) : ℤ) := by
      unfold convolution
      apply Finset.sum_congr rfl
      intro k hk
      simp [ite_mul, Finset.mem_range]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [finite_pent_coeff i (by have hh := mem_range.mp hi; omega), sum_mul]
private def partValues : Array ℕ := #[1, 1, 2, 3, 5, 7, 11, 15,
    22, 30, 42, 56, 77, 101, 135, 176,
    231, 297, 385, 490, 627, 792, 1002, 1255,
    1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842,
    8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185,
    37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754,
    147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276,
    526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499,
    1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205,
    5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650,
    15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673,
    44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419,
    118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950,
    304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203,
    761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665,
    1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295,
    4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076,
    10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757,
    22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582,
    49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555,
    107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102,
    228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830,
    476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527,
    980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652,
    1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125,
    3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490,
    7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287,
    15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615,
    29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712,
    56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585,
    105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026,
    197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680,
    365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615,
    670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606,
    1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075,
    2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053,
    3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088,
    6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104,
    12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945,
    21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830,
    37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544,
    64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325,
    110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753,
    188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076,
    318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020,
    536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427,
    899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054,
    1498478743590581081, 1596675274490756791]

private def v (n : ℕ) : ℤ := (partValues[n]?.getD 0 : ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem checked_convolution (n : ℕ) (hn : n ≤ 377) :
    convolution v n = if n = 0 then 1 else 0 := by
  interval_cases n <;> decide

private theorem convolution_split (f : ℕ → ℤ) (n : ℕ) :
    convolution f n =
      (∑ k ∈ (range 32).erase 15, if pentagonal (eIndex k) ≤ n then
        (-1)^(eIndex k).natAbs * f (n - pentagonal (eIndex k)) else 0) + f n := by
  unfold convolution
  rw [← Finset.sum_erase_add _ _ (show (15:ℕ) ∈ range 32 by decide)]
  simp [eIndex, pentagonal_def]

private theorem checked_partition (n : ℕ) (hn : n ≤ 377) :
    Fintype.card (Nat.Partition n) = partValues[n]?.getD 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let f (j : ℕ) : ℤ := (Fintype.card (Nat.Partition j) : ℤ)
    have h1 : convolution f n = if n = 0 then 1 else 0 := part_convolution n hn
    have h2 := checked_convolution n hn
    rw [convolution_split] at h1 h2
    have h3 :
        (∑ k ∈ (range 32).erase 15, if pentagonal (eIndex k) ≤ n then
          (-1)^(eIndex k).natAbs * f (n - pentagonal (eIndex k)) else 0) =
        (∑ k ∈ (range 32).erase 15, if pentagonal (eIndex k) ≤ n then
          (-1)^(eIndex k).natAbs * v (n - pentagonal (eIndex k)) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : pentagonal (eIndex k) ≤ n
      · simp only [if_pos h]
        have hne : k ≠ 15 := (mem_erase.mp hk).1
        have hp : 0 < pentagonal (eIndex k) := by
          by_contra! he
          have hz : pentagonal (eIndex k) = pentagonal 0 := by
            have hp0 : pentagonal 0 = 0 := by decide
            omega
          have heq := pentagonal_injective hz
          unfold eIndex at heq
          exact hne (by omega)
        rw [show f (n - pentagonal (eIndex k)) = v (n - pentagonal (eIndex k)) from
          congrArg (fun x : ℕ => (x:ℤ)) (ih _ (by omega) (by omega))]
      · simp [h]
    rw [h3] at h1
    have he : f n = v n := by omega
    exact Int.ofNat.inj he

open OMA.S_oeis_a278209

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The exact checked partition table contains every residue modulo 64 and 81. -/
theorem covers64or81 {m : ℕ} (hm : m = 64 ∨ m = 81) (r : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 377 ∧ p k ≡ r [MOD m] := by
  let values := partValues
  let w64 : Array ℕ := #[66, 1, 2, 3, 26, 4, 28, 5,
    128, 48, 57, 6, 55, 12, 65, 7,
    122, 39, 47, 121, 58, 29, 8, 77,
    21, 73, 40, 63, 74, 32, 9, 33,
    70, 61, 110, 35, 30, 13, 25, 16,
    255, 17, 10, 54, 84, 144, 45, 92,
    15, 150, 86, 20, 113, 52, 42, 68,
    11, 36, 31, 169, 62, 85, 64, 165]
  let w81 : Array ℕ := #[39, 1, 2, 3, 19, 4, 26, 5,
    92, 207, 37, 6, 57, 27, 15, 7,
    161, 159, 33, 377, 13, 51, 8, 49,
    97, 50, 90, 266, 54, 29, 9, 59,
    65, 41, 45, 66, 24, 139, 31, 75,
    23, 84, 10, 73, 136, 88, 72, 67,
    193, 64, 94, 180, 81, 120, 14, 134,
    11, 111, 99, 87, 20, 18, 185, 21,
    150, 69, 104, 95, 121, 16, 143, 58,
    162, 28, 108, 102, 36, 12, 40, 34,
    56]


  have hp : ∀ k ≤ 377, p k = values[k]?.getD 0 := checked_partition
  have h64 : ∀ b : Fin 64, let k := w64[b.val]?.getD 0
      1 ≤ k ∧ k ≤ 377 ∧ values[k]?.getD 0 % 64 = b.val := by decide
  have h81 : ∀ b : Fin 81, let k := w81[b.val]?.getD 0
      1 ≤ k ∧ k ≤ 377 ∧ values[k]?.getD 0 % 81 = b.val := by decide
  rcases hm with rfl | rfl
  · let b : Fin 64 := ⟨r % 64, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hlo, hhi, hres⟩ := h64 b
    refine ⟨w64[b.val]?.getD 0, hlo, hhi, ?_⟩
    change p (w64[b.val]?.getD 0) % 64 = r % 64
    rw [hp _ hhi]
    exact hres
  · let b : Fin 81 := ⟨r % 81, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hlo, hhi, hres⟩ := h81 b
    refine ⟨w81[b.val]?.getD 0, hlo, hhi, ?_⟩
    change p (w81[b.val]?.getD 0) % 81 = r % 81
    rw [hp _ hhi]
    exact hres

/-- Only powers of two with exponents at least seven remain on the binary side. -/
def H1 : Prop := ∀ e : ℕ, 6 < e → ∀ r : ℕ, ∃ k : ℕ, 1 ≤ k ∧ p k ≡ r [MOD 2^e]

/-- Only powers of three with exponents at least five remain on the ternary side. -/
def H2 : Prop := ∀ e : ℕ, 4 < e → ∀ r : ℕ, ∃ k : ℕ, 1 ≤ k ∧ p k ≡ r [MOD 3^e]

theorem main : H1 → H2 → OMA.R_oeis_a278209_R1.H2 := by
  intro hbin hter q e hq r
  rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · by_cases he : 6 < e
    · exact hbin e he r
    · obtain ⟨k, hk, _, h⟩ := covers64or81 (Or.inl rfl) r
      exact ⟨k, hk, h.of_dvd (pow_dvd_pow 2 (show e ≤ 6 by omega))⟩
  · by_cases he : 4 < e
    · exact hter e he r
    · obtain ⟨k, hk, _, h⟩ := covers64or81 (Or.inr rfl) r
      exact ⟨k, hk, h.of_dvd (pow_dvd_pow 3 (show e ≤ 4 by omega))⟩

end OMA.R_oeis_a278209_R1_H2_R1
