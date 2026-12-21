import OMAReductions.R_oeis_a245203_R1_H2_R1_H2_R1

/-!
# Symmetric prime pairs for 1,024 further centers

For each n from 1171 through 2194, certify an offset k such that both
4(n-k)+3 and 4(n+k)+3 are prime. Each offset is at most 135.
Source: https://oeis.org/A245203
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 1000000 in
private theorem block0 (n : ℕ) (hl : 1171 ≤ n) (hu : n ≤ 1202) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block1 (n : ℕ) (hl : 1203 ≤ n) (hu : n ≤ 1234) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block2 (n : ℕ) (hl : 1235 ≤ n) (hu : n ≤ 1266) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block3 (n : ℕ) (hl : 1267 ≤ n) (hu : n ≤ 1298) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨32, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block4 (n : ℕ) (hl : 1299 ≤ n) (hu : n ≤ 1330) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨66, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨43, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block5 (n : ℕ) (hl : 1331 ≤ n) (hu : n ≤ 1362) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨69, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨96, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block6 (n : ℕ) (hl : 1363 ≤ n) (hu : n ≤ 1394) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block7 (n : ℕ) (hl : 1395 ≤ n) (hu : n ≤ 1426) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨51, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block8 (n : ℕ) (hl : 1427 ≤ n) (hu : n ≤ 1458) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block9 (n : ℕ) (hl : 1459 ≤ n) (hu : n ≤ 1490) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨78, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block10 (n : ℕ) (hl : 1491 ≤ n) (hu : n ≤ 1522) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block11 (n : ℕ) (hl : 1523 ≤ n) (hu : n ≤ 1554) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨28, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨102, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block12 (n : ℕ) (hl : 1555 ≤ n) (hu : n ≤ 1586) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨63, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block13 (n : ℕ) (hl : 1587 ≤ n) (hu : n ≤ 1618) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨38, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨81, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block14 (n : ℕ) (hl : 1619 ≤ n) (hu : n ≤ 1650) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨54, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨51, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨69, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block15 (n : ℕ) (hl : 1651 ≤ n) (hu : n ≤ 1682) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨81, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block16 (n : ℕ) (hl : 1683 ≤ n) (hu : n ≤ 1714) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨51, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨108, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨32, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block17 (n : ℕ) (hl : 1715 ≤ n) (hu : n ≤ 1746) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨66, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block18 (n : ℕ) (hl : 1747 ≤ n) (hu : n ≤ 1778) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block19 (n : ℕ) (hl : 1779 ≤ n) (hu : n ≤ 1810) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨66, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨55, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨66, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨28, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block20 (n : ℕ) (hl : 1811 ≤ n) (hu : n ≤ 1842) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨84, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨34, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block21 (n : ℕ) (hl : 1843 ≤ n) (hu : n ≤ 1874) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨120, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨48, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨40, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block22 (n : ℕ) (hl : 1875 ≤ n) (hu : n ≤ 1906) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨81, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨96, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block23 (n : ℕ) (hl : 1907 ≤ n) (hu : n ≤ 1938) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨40, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨135, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block24 (n : ℕ) (hl : 1939 ≤ n) (hu : n ≤ 1970) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨40, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨63, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨63, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨44, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block25 (n : ℕ) (hl : 1971 ≤ n) (hu : n ≤ 2002) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨54, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨78, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block26 (n : ℕ) (hl : 2003 ≤ n) (hu : n ≤ 2034) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨24, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨51, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block27 (n : ℕ) (hl : 2035 ≤ n) (hu : n ≤ 2066) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨69, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨69, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block28 (n : ℕ) (hl : 2067 ≤ n) (hu : n ≤ 2098) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨26, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨36, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨93, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨78, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨54, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block29 (n : ℕ) (hl : 2099 ≤ n) (hu : n ≤ 2130) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨72, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨52, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block30 (n : ℕ) (hl : 2131 ≤ n) (hu : n ≤ 2162) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨72, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨48, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨90, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 1000000 in
private theorem block31 (n : ℕ) (hl : 2163 ≤ n) (hu : n ≤ 2194) :
    ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  interval_cases n
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨42, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨72, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨0, by decide, by decide, by norm_num, by norm_num⟩

private theorem bounded (n : ℕ) (hn : 1170 < n) (hu : n ≤ 2194) :
    ∃ k : ℕ, k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime := by
  suffices ∃ k : ℕ, k ≤ 135 ∧ k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime by
    obtain ⟨k,_,h⟩ := this
    exact ⟨k,h⟩
  by_cases b0 : n ≤ 1202
  · exact block0 n (by omega) b0
  by_cases b1 : n ≤ 1234
  · exact block1 n (by omega) b1
  by_cases b2 : n ≤ 1266
  · exact block2 n (by omega) b2
  by_cases b3 : n ≤ 1298
  · exact block3 n (by omega) b3
  by_cases b4 : n ≤ 1330
  · exact block4 n (by omega) b4
  by_cases b5 : n ≤ 1362
  · exact block5 n (by omega) b5
  by_cases b6 : n ≤ 1394
  · exact block6 n (by omega) b6
  by_cases b7 : n ≤ 1426
  · exact block7 n (by omega) b7
  by_cases b8 : n ≤ 1458
  · exact block8 n (by omega) b8
  by_cases b9 : n ≤ 1490
  · exact block9 n (by omega) b9
  by_cases b10 : n ≤ 1522
  · exact block10 n (by omega) b10
  by_cases b11 : n ≤ 1554
  · exact block11 n (by omega) b11
  by_cases b12 : n ≤ 1586
  · exact block12 n (by omega) b12
  by_cases b13 : n ≤ 1618
  · exact block13 n (by omega) b13
  by_cases b14 : n ≤ 1650
  · exact block14 n (by omega) b14
  by_cases b15 : n ≤ 1682
  · exact block15 n (by omega) b15
  by_cases b16 : n ≤ 1714
  · exact block16 n (by omega) b16
  by_cases b17 : n ≤ 1746
  · exact block17 n (by omega) b17
  by_cases b18 : n ≤ 1778
  · exact block18 n (by omega) b18
  by_cases b19 : n ≤ 1810
  · exact block19 n (by omega) b19
  by_cases b20 : n ≤ 1842
  · exact block20 n (by omega) b20
  by_cases b21 : n ≤ 1874
  · exact block21 n (by omega) b21
  by_cases b22 : n ≤ 1906
  · exact block22 n (by omega) b22
  by_cases b23 : n ≤ 1938
  · exact block23 n (by omega) b23
  by_cases b24 : n ≤ 1970
  · exact block24 n (by omega) b24
  by_cases b25 : n ≤ 2002
  · exact block25 n (by omega) b25
  by_cases b26 : n ≤ 2034
  · exact block26 n (by omega) b26
  by_cases b27 : n ≤ 2066
  · exact block27 n (by omega) b27
  by_cases b28 : n ≤ 2098
  · exact block28 n (by omega) b28
  by_cases b29 : n ≤ 2130
  · exact block29 n (by omega) b29
  by_cases b30 : n ≤ 2162
  · exact block30 n (by omega) b30
  exact block31 n (by omega) hu

def H1 : Prop := ∀ n : ℕ, 2194 < n → Even n → ¬ (4*n+3).Prime →
  ∃ k : ℕ, k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime

def H2 : Prop := ∀ n : ℕ, 2194 < n → Odd n → ¬ (4*n+3).Prime →
  ∃ k : ℕ, k ≤ n ∧ (4*(n-k)+3).Prime ∧ (4*(n+k)+3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a245203_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hu : n ≤ 2194
  · exact bounded n hn hu
  by_cases hp : (4*n+3).Prime
  · exact ⟨0, Nat.zero_le _, by simpa using hp, by simpa using hp⟩
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n (by omega) he hp
  · exact h2 n (by omega) ho hp

end OMA.R_oeis_a245203_R1_H2_R1_H2_R1_H2_R1

