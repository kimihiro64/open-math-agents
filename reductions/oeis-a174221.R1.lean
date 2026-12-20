import OMAStatements.S_oeis_a174221

/-!
The PrimeLatz orbit through 11 returns to 11 after 30 steps.
Every positive odd seed at most 81 reaches that orbit.
The next primes on each path are certified by primality and
explicit exclusion of every integer in the intervening gaps.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a174221_R1

open OMA.S_oeis_a174221

private theorem nextEq {n p : ℕ} (hlt : n < p) (hp : p.Prime)
    (hgap : ∀ q : ℕ, n < q → q < p → ¬ q.Prime) : nextPrime n = p := by
  unfold nextPrime
  refine IsLeast.csInf_eq ⟨⟨hlt, hp⟩, ?_⟩
  intro q hq
  change n < q ∧ q.Prime at hq
  by_contra hn
  exact hgap q hq.1 (by omega) hq.2

private theorem primeLatz_even {n : ℕ} (hn : n % 2 = 0) :
    primeLatz n = n / 2 := by simp [primeLatz, hn]

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime5 : Nat.Prime 5 := by norm_num
private theorem prime7 : Nat.Prime 7 := by norm_num
private theorem prime11 : Nat.Prime 11 := by norm_num
private theorem prime13 : Nat.Prime 13 := by norm_num
private theorem prime17 : Nat.Prime 17 := by norm_num
private theorem prime19 : Nat.Prime 19 := by norm_num
private theorem prime23 : Nat.Prime 23 := by norm_num
private theorem prime29 : Nat.Prime 29 := by norm_num
private theorem prime31 : Nat.Prime 31 := by norm_num
private theorem prime37 : Nat.Prime 37 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime43 : Nat.Prime 43 := by norm_num
private theorem prime47 : Nat.Prime 47 := by norm_num
private theorem prime53 : Nat.Prime 53 := by norm_num
private theorem prime59 : Nat.Prime 59 := by norm_num
private theorem prime61 : Nat.Prime 61 := by norm_num
private theorem prime67 : Nat.Prime 67 := by norm_num
private theorem prime71 : Nat.Prime 71 := by norm_num
private theorem prime73 : Nat.Prime 73 := by norm_num
private theorem prime79 : Nat.Prime 79 := by norm_num
private theorem prime83 : Nat.Prime 83 := by norm_num
private theorem prime89 : Nat.Prime 89 := by norm_num
private theorem prime97 : Nat.Prime 97 := by norm_num
private theorem prime101 : Nat.Prime 101 := by norm_num
private theorem prime103 : Nat.Prime 103 := by norm_num
private theorem prime107 : Nat.Prime 107 := by norm_num
private theorem prime109 : Nat.Prime 109 := by norm_num
private theorem prime113 : Nat.Prime 113 := by norm_num
private theorem prime127 : Nat.Prime 127 := by norm_num
private theorem prime131 : Nat.Prime 131 := by norm_num
private theorem prime137 : Nat.Prime 137 := by norm_num
private theorem prime139 : Nat.Prime 139 := by norm_num
private theorem prime149 : Nat.Prime 149 := by norm_num
private theorem prime151 : Nat.Prime 151 := by norm_num
private theorem prime157 : Nat.Prime 157 := by norm_num
private theorem prime163 : Nat.Prime 163 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime173 : Nat.Prime 173 := by norm_num
private theorem prime179 : Nat.Prime 179 := by norm_num
private theorem prime181 : Nat.Prime 181 := by norm_num
private theorem prime191 : Nat.Prime 191 := by norm_num
private theorem prime193 : Nat.Prime 193 := by norm_num
private theorem prime197 : Nat.Prime 197 := by norm_num
private theorem prime199 : Nat.Prime 199 := by norm_num
private theorem prime211 : Nat.Prime 211 := by norm_num
private theorem prime223 : Nat.Prime 223 := by norm_num
private theorem prime227 : Nat.Prime 227 := by norm_num
private theorem prime229 : Nat.Prime 229 := by norm_num
private theorem prime233 : Nat.Prime 233 := by norm_num
private theorem prime239 : Nat.Prime 239 := by norm_num
private theorem prime251 : Nat.Prime 251 := by norm_num
private theorem prime257 : Nat.Prime 257 := by norm_num
private theorem prime263 : Nat.Prime 263 := by norm_num
private theorem prime269 : Nat.Prime 269 := by norm_num
private theorem prime307 : Nat.Prime 307 := by norm_num
private theorem prime311 : Nat.Prime 311 := by norm_num
private theorem prime313 : Nat.Prime 313 := by norm_num
private theorem prime347 : Nat.Prime 347 := by norm_num
private theorem prime349 : Nat.Prime 349 := by norm_num
private theorem prime353 : Nat.Prime 353 := by norm_num
private theorem prime359 : Nat.Prime 359 := by norm_num
private theorem prime367 : Nat.Prime 367 := by norm_num
private theorem prime373 : Nat.Prime 373 := by norm_num
private theorem prime379 : Nat.Prime 379 := by norm_num
private theorem prime419 : Nat.Prime 419 := by norm_num
private theorem prime421 : Nat.Prime 421 := by norm_num
private theorem prime431 : Nat.Prime 431 := by norm_num
private theorem prime433 : Nat.Prime 433 := by norm_num
private theorem prime439 : Nat.Prime 439 := by norm_num
private theorem prime443 : Nat.Prime 443 := by norm_num
private theorem prime449 : Nat.Prime 449 := by norm_num
private theorem prime457 : Nat.Prime 457 := by norm_num
private theorem prime523 : Nat.Prime 523 := by norm_num
private theorem prime541 : Nat.Prime 541 := by norm_num
private theorem prime547 : Nat.Prime 547 := by norm_num
private theorem prime557 : Nat.Prime 557 := by norm_num
private theorem prime563 : Nat.Prime 563 := by norm_num
private theorem prime569 : Nat.Prime 569 := by norm_num
private theorem prime571 : Nat.Prime 571 := by norm_num
private theorem prime577 : Nat.Prime 577 := by norm_num
private theorem prime701 : Nat.Prime 701 := by norm_num
private theorem prime709 : Nat.Prime 709 := by norm_num
private theorem prime719 : Nat.Prime 719 := by norm_num
private theorem prime743 : Nat.Prime 743 := by norm_num
private theorem prime751 : Nat.Prime 751 := by norm_num
private theorem prime757 : Nat.Prime 757 := by norm_num
private theorem prime853 : Nat.Prime 853 := by norm_num
private theorem prime857 : Nat.Prime 857 := by norm_num
private theorem prime859 : Nat.Prime 859 := by norm_num
private theorem prime863 : Nat.Prime 863 := by norm_num
private theorem prime907 : Nat.Prime 907 := by norm_num
private theorem prime911 : Nat.Prime 911 := by norm_num
private theorem prime919 : Nat.Prime 919 := by norm_num
private theorem prime1091 : Nat.Prime 1091 := by norm_num
private theorem prime1093 : Nat.Prime 1093 := by norm_num
private theorem prime1097 : Nat.Prime 1097 := by norm_num
private theorem prime1103 : Nat.Prime 1103 := by norm_num
private theorem prime1109 : Nat.Prime 1109 := by norm_num
private theorem prime1117 : Nat.Prime 1117 := by norm_num
private theorem prime1151 : Nat.Prime 1151 := by norm_num
private theorem prime1153 : Nat.Prime 1153 := by norm_num
private theorem prime1163 : Nat.Prime 1163 := by norm_num
private theorem prime2203 : Nat.Prime 2203 := by norm_num
private theorem prime2207 : Nat.Prime 2207 := by norm_num
private theorem prime2213 : Nat.Prime 2213 := by norm_num
private theorem prime2221 : Nat.Prime 2221 := by norm_num
private theorem prime2237 : Nat.Prime 2237 := by norm_num
private theorem prime2239 : Nat.Prime 2239 := by norm_num

private theorem next1 : nextPrime 1 = 2 := by
  apply nextEq (by decide) prime2
  intro q hl hr
  interval_cases q

private theorem next2 : nextPrime 2 = 3 := by
  apply nextEq (by decide) prime3
  intro q hl hr
  interval_cases q

private theorem next3 : nextPrime 3 = 5 := by
  apply nextEq (by decide) prime5
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next5 : nextPrime 5 = 7 := by
  apply nextEq (by decide) prime7
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next7 : nextPrime 7 = 11 := by
  apply nextEq (by decide) prime11
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next9 : nextPrime 9 = 11 := by
  apply nextEq (by decide) prime11
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next11 : nextPrime 11 = 13 := by
  apply nextEq (by decide) prime13
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next13 : nextPrime 13 = 17 := by
  apply nextEq (by decide) prime17
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next15 : nextPrime 15 = 17 := by
  apply nextEq (by decide) prime17
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next17 : nextPrime 17 = 19 := by
  apply nextEq (by decide) prime19
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next19 : nextPrime 19 = 23 := by
  apply nextEq (by decide) prime23
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next21 : nextPrime 21 = 23 := by
  apply nextEq (by decide) prime23
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next23 : nextPrime 23 = 29 := by
  apply nextEq (by decide) prime29
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next25 : nextPrime 25 = 29 := by
  apply nextEq (by decide) prime29
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next27 : nextPrime 27 = 29 := by
  apply nextEq (by decide) prime29
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next29 : nextPrime 29 = 31 := by
  apply nextEq (by decide) prime31
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next31 : nextPrime 31 = 37 := by
  apply nextEq (by decide) prime37
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next33 : nextPrime 33 = 37 := by
  apply nextEq (by decide) prime37
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next35 : nextPrime 35 = 37 := by
  apply nextEq (by decide) prime37
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next37 : nextPrime 37 = 41 := by
  apply nextEq (by decide) prime41
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next39 : nextPrime 39 = 41 := by
  apply nextEq (by decide) prime41
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next41 : nextPrime 41 = 43 := by
  apply nextEq (by decide) prime43
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next43 : nextPrime 43 = 47 := by
  apply nextEq (by decide) prime47
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next45 : nextPrime 45 = 47 := by
  apply nextEq (by decide) prime47
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next47 : nextPrime 47 = 53 := by
  apply nextEq (by decide) prime53
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next49 : nextPrime 49 = 53 := by
  apply nextEq (by decide) prime53
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next51 : nextPrime 51 = 53 := by
  apply nextEq (by decide) prime53
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next53 : nextPrime 53 = 59 := by
  apply nextEq (by decide) prime59
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next55 : nextPrime 55 = 59 := by
  apply nextEq (by decide) prime59
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next57 : nextPrime 57 = 59 := by
  apply nextEq (by decide) prime59
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next59 : nextPrime 59 = 61 := by
  apply nextEq (by decide) prime61
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next61 : nextPrime 61 = 67 := by
  apply nextEq (by decide) prime67
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next63 : nextPrime 63 = 67 := by
  apply nextEq (by decide) prime67
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next65 : nextPrime 65 = 67 := by
  apply nextEq (by decide) prime67
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next67 : nextPrime 67 = 71 := by
  apply nextEq (by decide) prime71
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next69 : nextPrime 69 = 71 := by
  apply nextEq (by decide) prime71
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next71 : nextPrime 71 = 73 := by
  apply nextEq (by decide) prime73
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next73 : nextPrime 73 = 79 := by
  apply nextEq (by decide) prime79
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next75 : nextPrime 75 = 79 := by
  apply nextEq (by decide) prime79
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next77 : nextPrime 77 = 79 := by
  apply nextEq (by decide) prime79
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next79 : nextPrime 79 = 83 := by
  apply nextEq (by decide) prime83
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next81 : nextPrime 81 = 83 := by
  apply nextEq (by decide) prime83
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next83 : nextPrime 83 = 89 := by
  apply nextEq (by decide) prime89
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next85 : nextPrime 85 = 89 := by
  apply nextEq (by decide) prime89
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next87 : nextPrime 87 = 89 := by
  apply nextEq (by decide) prime89
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next89 : nextPrime 89 = 97 := by
  apply nextEq (by decide) prime97
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next93 : nextPrime 93 = 97 := by
  apply nextEq (by decide) prime97
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next97 : nextPrime 97 = 101 := by
  apply nextEq (by decide) prime101
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next101 : nextPrime 101 = 103 := by
  apply nextEq (by decide) prime103
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next103 : nextPrime 103 = 107 := by
  apply nextEq (by decide) prime107
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next105 : nextPrime 105 = 107 := by
  apply nextEq (by decide) prime107
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next107 : nextPrime 107 = 109 := by
  apply nextEq (by decide) prime109
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next109 : nextPrime 109 = 113 := by
  apply nextEq (by decide) prime113
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next111 : nextPrime 111 = 113 := by
  apply nextEq (by decide) prime113
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next113 : nextPrime 113 = 127 := by
  apply nextEq (by decide) prime127
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next121 : nextPrime 121 = 127 := by
  apply nextEq (by decide) prime127
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next127 : nextPrime 127 = 131 := by
  apply nextEq (by decide) prime131
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next129 : nextPrime 129 = 131 := by
  apply nextEq (by decide) prime131
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next131 : nextPrime 131 = 137 := by
  apply nextEq (by decide) prime137
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next137 : nextPrime 137 = 139 := by
  apply nextEq (by decide) prime139
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next139 : nextPrime 139 = 149 := by
  apply nextEq (by decide) prime149
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next145 : nextPrime 145 = 149 := by
  apply nextEq (by decide) prime149
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next149 : nextPrime 149 = 151 := by
  apply nextEq (by decide) prime151
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next151 : nextPrime 151 = 157 := by
  apply nextEq (by decide) prime157
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next153 : nextPrime 153 = 157 := by
  apply nextEq (by decide) prime157
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next157 : nextPrime 157 = 163 := by
  apply nextEq (by decide) prime163
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next163 : nextPrime 163 = 167 := by
  apply nextEq (by decide) prime167
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next167 : nextPrime 167 = 173 := by
  apply nextEq (by decide) prime173
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next173 : nextPrime 173 = 179 := by
  apply nextEq (by decide) prime179
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next175 : nextPrime 175 = 179 := by
  apply nextEq (by decide) prime179
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next179 : nextPrime 179 = 181 := by
  apply nextEq (by decide) prime181
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next181 : nextPrime 181 = 191 := by
  apply nextEq (by decide) prime191
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next187 : nextPrime 187 = 191 := by
  apply nextEq (by decide) prime191
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next191 : nextPrime 191 = 193 := by
  apply nextEq (by decide) prime193
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next193 : nextPrime 193 = 197 := by
  apply nextEq (by decide) prime197
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next197 : nextPrime 197 = 199 := by
  apply nextEq (by decide) prime199
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next199 : nextPrime 199 = 211 := by
  apply nextEq (by decide) prime211
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next211 : nextPrime 211 = 223 := by
  apply nextEq (by decide) prime223
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next217 : nextPrime 217 = 223 := by
  apply nextEq (by decide) prime223
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next223 : nextPrime 223 = 227 := by
  apply nextEq (by decide) prime227
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next227 : nextPrime 227 = 229 := by
  apply nextEq (by decide) prime229
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next229 : nextPrime 229 = 233 := by
  apply nextEq (by decide) prime233
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next233 : nextPrime 233 = 239 := by
  apply nextEq (by decide) prime239
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next241 : nextPrime 241 = 251 := by
  apply nextEq (by decide) prime251
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next251 : nextPrime 251 = 257 := by
  apply nextEq (by decide) prime257
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next253 : nextPrime 253 = 257 := by
  apply nextEq (by decide) prime257
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next257 : nextPrime 257 = 263 := by
  apply nextEq (by decide) prime263
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next263 : nextPrime 263 = 269 := by
  apply nextEq (by decide) prime269
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next301 : nextPrime 301 = 307 := by
  apply nextEq (by decide) prime307
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next307 : nextPrime 307 = 311 := by
  apply nextEq (by decide) prime311
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next311 : nextPrime 311 = 313 := by
  apply nextEq (by decide) prime313
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next341 : nextPrime 341 = 347 := by
  apply nextEq (by decide) prime347
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next347 : nextPrime 347 = 349 := by
  apply nextEq (by decide) prime349
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next349 : nextPrime 349 = 353 := by
  apply nextEq (by decide) prime353
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next353 : nextPrime 353 = 359 := by
  apply nextEq (by decide) prime359
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next359 : nextPrime 359 = 367 := by
  apply nextEq (by decide) prime367
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next363 : nextPrime 363 = 367 := by
  apply nextEq (by decide) prime367
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next367 : nextPrime 367 = 373 := by
  apply nextEq (by decide) prime373
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next373 : nextPrime 373 = 379 := by
  apply nextEq (by decide) prime379
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next415 : nextPrime 415 = 419 := by
  apply nextEq (by decide) prime419
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next419 : nextPrime 419 = 421 := by
  apply nextEq (by decide) prime421
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next421 : nextPrime 421 = 431 := by
  apply nextEq (by decide) prime431
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next429 : nextPrime 429 = 431 := by
  apply nextEq (by decide) prime431
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next431 : nextPrime 431 = 433 := by
  apply nextEq (by decide) prime433
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next433 : nextPrime 433 = 439 := by
  apply nextEq (by decide) prime439
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next439 : nextPrime 439 = 443 := by
  apply nextEq (by decide) prime443
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next441 : nextPrime 441 = 443 := by
  apply nextEq (by decide) prime443
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next443 : nextPrime 443 = 449 := by
  apply nextEq (by decide) prime449
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next449 : nextPrime 449 = 457 := by
  apply nextEq (by decide) prime457
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next521 : nextPrime 521 = 523 := by
  apply nextEq (by decide) prime523
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next523 : nextPrime 523 = 541 := by
  apply nextEq (by decide) prime541
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next533 : nextPrime 533 = 541 := by
  apply nextEq (by decide) prime541
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next541 : nextPrime 541 = 547 := by
  apply nextEq (by decide) prime547
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next547 : nextPrime 547 = 557 := by
  apply nextEq (by decide) prime557
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next557 : nextPrime 557 = 563 := by
  apply nextEq (by decide) prime563
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next563 : nextPrime 563 = 569 := by
  apply nextEq (by decide) prime569
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next565 : nextPrime 565 = 569 := by
  apply nextEq (by decide) prime569
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next569 : nextPrime 569 = 571 := by
  apply nextEq (by decide) prime571
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next571 : nextPrime 571 = 577 := by
  apply nextEq (by decide) prime577
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next695 : nextPrime 695 = 701 := by
  apply nextEq (by decide) prime701
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next701 : nextPrime 701 = 709 := by
  apply nextEq (by decide) prime709
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next709 : nextPrime 709 = 719 := by
  apply nextEq (by decide) prime719
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next741 : nextPrime 741 = 743 := by
  apply nextEq (by decide) prime743
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next743 : nextPrime 743 = 751 := by
  apply nextEq (by decide) prime751
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next751 : nextPrime 751 = 757 := by
  apply nextEq (by decide) prime757
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next843 : nextPrime 843 = 853 := by
  apply nextEq (by decide) prime853
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next853 : nextPrime 853 = 857 := by
  apply nextEq (by decide) prime857
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next857 : nextPrime 857 = 859 := by
  apply nextEq (by decide) prime859
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next859 : nextPrime 859 = 863 := by
  apply nextEq (by decide) prime863
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next895 : nextPrime 895 = 907 := by
  apply nextEq (by decide) prime907
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 29) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next907 : nextPrime 907 = 911 := by
  apply nextEq (by decide) prime911
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next911 : nextPrime 911 = 919 := by
  apply nextEq (by decide) prime919
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1089 : nextPrime 1089 = 1091 := by
  apply nextEq (by decide) prime1091
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1091 : nextPrime 1091 = 1093 := by
  apply nextEq (by decide) prime1093
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1093 : nextPrime 1093 = 1097 := by
  apply nextEq (by decide) prime1097
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1101 : nextPrime 1101 = 1103 := by
  apply nextEq (by decide) prime1103
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1103 : nextPrime 1103 = 1109 := by
  apply nextEq (by decide) prime1109
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1109 : nextPrime 1109 = 1117 := by
  apply nextEq (by decide) prime1117
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1141 : nextPrime 1141 = 1151 := by
  apply nextEq (by decide) prime1151
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1151 : nextPrime 1151 = 1153 := by
  apply nextEq (by decide) prime1153
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next1153 : nextPrime 1153 = 1163 := by
  apply nextEq (by decide) prime1163
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2185 : nextPrime 2185 = 2203 := by
  apply nextEq (by decide) prime2203
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 31) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2203 : nextPrime 2203 = 2207 := by
  apply nextEq (by decide) prime2207
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2207 : nextPrime 2207 = 2213 := by
  apply nextEq (by decide) prime2213
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 47) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2215 : nextPrime 2215 = 2221 := by
  apply nextEq (by decide) prime2221
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2221 : nextPrime 2221 = 2237 := by
  apply nextEq (by decide) prime2237
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem next2237 : nextPrime 2237 = 2239 := by
  apply nextEq (by decide) prime2239
  intro q hl hr
  interval_cases q
  · exact Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide)

private theorem step1 : primeLatz 1 = 11 := by
  rw [primeLatz, if_neg (by decide), next1, next2, next3]

private theorem step3 : primeLatz 3 = 26 := by
  rw [primeLatz, if_neg (by decide), next3, next5, next7]

private theorem step5 : primeLatz 5 = 36 := by
  rw [primeLatz, if_neg (by decide), next5, next7, next11]

private theorem step7 : primeLatz 7 = 48 := by
  rw [primeLatz, if_neg (by decide), next7, next11, next13]

private theorem step9 : primeLatz 9 = 50 := by
  rw [primeLatz, if_neg (by decide), next9, next11, next13]

private theorem step11 : primeLatz 11 = 60 := by
  rw [primeLatz, if_neg (by decide), next11, next13, next17]

private theorem step13 : primeLatz 13 = 72 := by
  rw [primeLatz, if_neg (by decide), next13, next17, next19]

private theorem step15 : primeLatz 15 = 74 := by
  rw [primeLatz, if_neg (by decide), next15, next17, next19]

private theorem step17 : primeLatz 17 = 88 := by
  rw [primeLatz, if_neg (by decide), next17, next19, next23]

private theorem step19 : primeLatz 19 = 102 := by
  rw [primeLatz, if_neg (by decide), next19, next23, next29]

private theorem step21 : primeLatz 21 = 104 := by
  rw [primeLatz, if_neg (by decide), next21, next23, next29]

private theorem step23 : primeLatz 23 = 120 := by
  rw [primeLatz, if_neg (by decide), next23, next29, next31]

private theorem step25 : primeLatz 25 = 122 := by
  rw [primeLatz, if_neg (by decide), next25, next29, next31]

private theorem step27 : primeLatz 27 = 124 := by
  rw [primeLatz, if_neg (by decide), next27, next29, next31]

private theorem step29 : primeLatz 29 = 138 := by
  rw [primeLatz, if_neg (by decide), next29, next31, next37]

private theorem step31 : primeLatz 31 = 152 := by
  rw [primeLatz, if_neg (by decide), next31, next37, next41]

private theorem step33 : primeLatz 33 = 154 := by
  rw [primeLatz, if_neg (by decide), next33, next37, next41]

private theorem step35 : primeLatz 35 = 156 := by
  rw [primeLatz, if_neg (by decide), next35, next37, next41]

private theorem step37 : primeLatz 37 = 168 := by
  rw [primeLatz, if_neg (by decide), next37, next41, next43]

private theorem step39 : primeLatz 39 = 170 := by
  rw [primeLatz, if_neg (by decide), next39, next41, next43]

private theorem step41 : primeLatz 41 = 184 := by
  rw [primeLatz, if_neg (by decide), next41, next43, next47]

private theorem step43 : primeLatz 43 = 202 := by
  rw [primeLatz, if_neg (by decide), next43, next47, next53]

private theorem step45 : primeLatz 45 = 204 := by
  rw [primeLatz, if_neg (by decide), next45, next47, next53]

private theorem step47 : primeLatz 47 = 220 := by
  rw [primeLatz, if_neg (by decide), next47, next53, next59]

private theorem step49 : primeLatz 49 = 222 := by
  rw [primeLatz, if_neg (by decide), next49, next53, next59]

private theorem step51 : primeLatz 51 = 224 := by
  rw [primeLatz, if_neg (by decide), next51, next53, next59]

private theorem step53 : primeLatz 53 = 240 := by
  rw [primeLatz, if_neg (by decide), next53, next59, next61]

private theorem step55 : primeLatz 55 = 242 := by
  rw [primeLatz, if_neg (by decide), next55, next59, next61]

private theorem step57 : primeLatz 57 = 244 := by
  rw [primeLatz, if_neg (by decide), next57, next59, next61]

private theorem step59 : primeLatz 59 = 258 := by
  rw [primeLatz, if_neg (by decide), next59, next61, next67]

private theorem step61 : primeLatz 61 = 272 := by
  rw [primeLatz, if_neg (by decide), next61, next67, next71]

private theorem step63 : primeLatz 63 = 274 := by
  rw [primeLatz, if_neg (by decide), next63, next67, next71]

private theorem step65 : primeLatz 65 = 276 := by
  rw [primeLatz, if_neg (by decide), next65, next67, next71]

private theorem step67 : primeLatz 67 = 290 := by
  rw [primeLatz, if_neg (by decide), next67, next71, next73]

private theorem step69 : primeLatz 69 = 292 := by
  rw [primeLatz, if_neg (by decide), next69, next71, next73]

private theorem step71 : primeLatz 71 = 306 := by
  rw [primeLatz, if_neg (by decide), next71, next73, next79]

private theorem step73 : primeLatz 73 = 324 := by
  rw [primeLatz, if_neg (by decide), next73, next79, next83]

private theorem step75 : primeLatz 75 = 326 := by
  rw [primeLatz, if_neg (by decide), next75, next79, next83]

private theorem step77 : primeLatz 77 = 328 := by
  rw [primeLatz, if_neg (by decide), next77, next79, next83]

private theorem step79 : primeLatz 79 = 348 := by
  rw [primeLatz, if_neg (by decide), next79, next83, next89]

private theorem step81 : primeLatz 81 = 350 := by
  rw [primeLatz, if_neg (by decide), next81, next83, next89]

private theorem step85 : primeLatz 85 = 372 := by
  rw [primeLatz, if_neg (by decide), next85, next89, next97]

private theorem step87 : primeLatz 87 = 374 := by
  rw [primeLatz, if_neg (by decide), next87, next89, next97]

private theorem step93 : primeLatz 93 = 394 := by
  rw [primeLatz, if_neg (by decide), next93, next97, next101]

private theorem step101 : primeLatz 101 = 420 := by
  rw [primeLatz, if_neg (by decide), next101, next103, next107]

private theorem step105 : primeLatz 105 = 434 := by
  rw [primeLatz, if_neg (by decide), next105, next107, next109]

private theorem step111 : primeLatz 111 = 482 := by
  rw [primeLatz, if_neg (by decide), next111, next113, next127]

private theorem step121 : primeLatz 121 = 516 := by
  rw [primeLatz, if_neg (by decide), next121, next127, next131]

private theorem step129 : primeLatz 129 = 536 := by
  rw [primeLatz, if_neg (by decide), next129, next131, next137]

private theorem step137 : primeLatz 137 = 576 := by
  rw [primeLatz, if_neg (by decide), next137, next139, next149]

private theorem step145 : primeLatz 145 = 602 := by
  rw [primeLatz, if_neg (by decide), next145, next149, next151]

private theorem step153 : primeLatz 153 = 640 := by
  rw [primeLatz, if_neg (by decide), next153, next157, next163]

private theorem step163 : primeLatz 163 = 682 := by
  rw [primeLatz, if_neg (by decide), next163, next167, next173]

private theorem step175 : primeLatz 175 = 726 := by
  rw [primeLatz, if_neg (by decide), next175, next179, next181]

private theorem step187 : primeLatz 187 = 768 := by
  rw [primeLatz, if_neg (by decide), next187, next191, next193]

private theorem step197 : primeLatz 197 = 830 := by
  rw [primeLatz, if_neg (by decide), next197, next199, next211]

private theorem step217 : primeLatz 217 = 896 := by
  rw [primeLatz, if_neg (by decide), next217, next223, next227]

private theorem step227 : primeLatz 227 = 928 := by
  rw [primeLatz, if_neg (by decide), next227, next229, next233]

private theorem step241 : primeLatz 241 = 1012 := by
  rw [primeLatz, if_neg (by decide), next241, next251, next257]

private theorem step253 : primeLatz 253 = 1042 := by
  rw [primeLatz, if_neg (by decide), next253, next257, next263]

private theorem step301 : primeLatz 301 = 1232 := by
  rw [primeLatz, if_neg (by decide), next301, next307, next311]

private theorem step341 : primeLatz 341 = 1390 := by
  rw [primeLatz, if_neg (by decide), next341, next347, next349]

private theorem step353 : primeLatz 353 = 1452 := by
  rw [primeLatz, if_neg (by decide), next353, next359, next367]

private theorem step363 : primeLatz 363 = 1482 := by
  rw [primeLatz, if_neg (by decide), next363, next367, next373]

private theorem step415 : primeLatz 415 = 1686 := by
  rw [primeLatz, if_neg (by decide), next415, next419, next421]

private theorem step429 : primeLatz 429 = 1732 := by
  rw [primeLatz, if_neg (by decide), next429, next431, next433]

private theorem step433 : primeLatz 433 = 1764 := by
  rw [primeLatz, if_neg (by decide), next433, next439, next443]

private theorem step441 : primeLatz 441 = 1790 := by
  rw [primeLatz, if_neg (by decide), next441, next443, next449]

private theorem step521 : primeLatz 521 = 2132 := by
  rw [primeLatz, if_neg (by decide), next521, next523, next541]

private theorem step533 : primeLatz 533 = 2178 := by
  rw [primeLatz, if_neg (by decide), next533, next541, next547]

private theorem step557 : primeLatz 557 = 2260 := by
  rw [primeLatz, if_neg (by decide), next557, next563, next569]

private theorem step565 : primeLatz 565 = 2282 := by
  rw [primeLatz, if_neg (by decide), next565, next569, next571]

private theorem step695 : primeLatz 695 = 2824 := by
  rw [primeLatz, if_neg (by decide), next695, next701, next709]

private theorem step741 : primeLatz 741 = 2992 := by
  rw [primeLatz, if_neg (by decide), next741, next743, next751]

private theorem step843 : primeLatz 843 = 3412 := by
  rw [primeLatz, if_neg (by decide), next843, next853, next857]

private theorem step853 : primeLatz 853 = 3432 := by
  rw [primeLatz, if_neg (by decide), next853, next857, next859]

private theorem step895 : primeLatz 895 = 3632 := by
  rw [primeLatz, if_neg (by decide), next895, next907, next911]

private theorem step1089 : primeLatz 1089 = 4370 := by
  rw [primeLatz, if_neg (by decide), next1089, next1091, next1093]

private theorem step1101 : primeLatz 1101 = 4430 := by
  rw [primeLatz, if_neg (by decide), next1101, next1103, next1109]

private theorem step1141 : primeLatz 1141 = 4608 := by
  rw [primeLatz, if_neg (by decide), next1141, next1151, next1153]

private theorem step2185 : primeLatz 2185 = 8808 := by
  rw [primeLatz, if_neg (by decide), next2185, next2203, next2207]

private theorem step2215 : primeLatz 2215 = 8912 := by
  rw [primeLatz, if_neg (by decide), next2215, next2221, next2237]

private theorem step6 : primeLatz 6 = 3 := (primeLatz_even (by decide))
private theorem step10 : primeLatz 10 = 5 := (primeLatz_even (by decide))
private theorem step12 : primeLatz 12 = 6 := (primeLatz_even (by decide))
private theorem step14 : primeLatz 14 = 7 := (primeLatz_even (by decide))
private theorem step18 : primeLatz 18 = 9 := (primeLatz_even (by decide))
private theorem step20 : primeLatz 20 = 10 := (primeLatz_even (by decide))
private theorem step22 : primeLatz 22 = 11 := (primeLatz_even (by decide))
private theorem step24 : primeLatz 24 = 12 := (primeLatz_even (by decide))
private theorem step26 : primeLatz 26 = 13 := (primeLatz_even (by decide))
private theorem step28 : primeLatz 28 = 14 := (primeLatz_even (by decide))
private theorem step30 : primeLatz 30 = 15 := (primeLatz_even (by decide))
private theorem step34 : primeLatz 34 = 17 := (primeLatz_even (by decide))
private theorem step36 : primeLatz 36 = 18 := (primeLatz_even (by decide))
private theorem step38 : primeLatz 38 = 19 := (primeLatz_even (by decide))
private theorem step40 : primeLatz 40 = 20 := (primeLatz_even (by decide))
private theorem step42 : primeLatz 42 = 21 := (primeLatz_even (by decide))
private theorem step44 : primeLatz 44 = 22 := (primeLatz_even (by decide))
private theorem step46 : primeLatz 46 = 23 := (primeLatz_even (by decide))
private theorem step48 : primeLatz 48 = 24 := (primeLatz_even (by decide))
private theorem step50 : primeLatz 50 = 25 := (primeLatz_even (by decide))
private theorem step52 : primeLatz 52 = 26 := (primeLatz_even (by decide))
private theorem step56 : primeLatz 56 = 28 := (primeLatz_even (by decide))
private theorem step58 : primeLatz 58 = 29 := (primeLatz_even (by decide))
private theorem step60 : primeLatz 60 = 30 := (primeLatz_even (by decide))
private theorem step62 : primeLatz 62 = 31 := (primeLatz_even (by decide))
private theorem step68 : primeLatz 68 = 34 := (primeLatz_even (by decide))
private theorem step72 : primeLatz 72 = 36 := (primeLatz_even (by decide))
private theorem step74 : primeLatz 74 = 37 := (primeLatz_even (by decide))
private theorem step76 : primeLatz 76 = 38 := (primeLatz_even (by decide))
private theorem step78 : primeLatz 78 = 39 := (primeLatz_even (by decide))
private theorem step80 : primeLatz 80 = 40 := (primeLatz_even (by decide))
private theorem step82 : primeLatz 82 = 41 := (primeLatz_even (by decide))
private theorem step84 : primeLatz 84 = 42 := (primeLatz_even (by decide))
private theorem step88 : primeLatz 88 = 44 := (primeLatz_even (by decide))
private theorem step92 : primeLatz 92 = 46 := (primeLatz_even (by decide))
private theorem step96 : primeLatz 96 = 48 := (primeLatz_even (by decide))
private theorem step102 : primeLatz 102 = 51 := (primeLatz_even (by decide))
private theorem step104 : primeLatz 104 = 52 := (primeLatz_even (by decide))
private theorem step110 : primeLatz 110 = 55 := (primeLatz_even (by decide))
private theorem step112 : primeLatz 112 = 56 := (primeLatz_even (by decide))
private theorem step116 : primeLatz 116 = 58 := (primeLatz_even (by decide))
private theorem step120 : primeLatz 120 = 60 := (primeLatz_even (by decide))
private theorem step122 : primeLatz 122 = 61 := (primeLatz_even (by decide))
private theorem step124 : primeLatz 124 = 62 := (primeLatz_even (by decide))
private theorem step134 : primeLatz 134 = 67 := (primeLatz_even (by decide))
private theorem step136 : primeLatz 136 = 68 := (primeLatz_even (by decide))
private theorem step138 : primeLatz 138 = 69 := (primeLatz_even (by decide))
private theorem step144 : primeLatz 144 = 72 := (primeLatz_even (by decide))
private theorem step146 : primeLatz 146 = 73 := (primeLatz_even (by decide))
private theorem step152 : primeLatz 152 = 76 := (primeLatz_even (by decide))
private theorem step154 : primeLatz 154 = 77 := (primeLatz_even (by decide))
private theorem step156 : primeLatz 156 = 78 := (primeLatz_even (by decide))
private theorem step160 : primeLatz 160 = 80 := (primeLatz_even (by decide))
private theorem step162 : primeLatz 162 = 81 := (primeLatz_even (by decide))
private theorem step164 : primeLatz 164 = 82 := (primeLatz_even (by decide))
private theorem step168 : primeLatz 168 = 84 := (primeLatz_even (by decide))
private theorem step170 : primeLatz 170 = 85 := (primeLatz_even (by decide))
private theorem step174 : primeLatz 174 = 87 := (primeLatz_even (by decide))
private theorem step184 : primeLatz 184 = 92 := (primeLatz_even (by decide))
private theorem step186 : primeLatz 186 = 93 := (primeLatz_even (by decide))
private theorem step192 : primeLatz 192 = 96 := (primeLatz_even (by decide))
private theorem step202 : primeLatz 202 = 101 := (primeLatz_even (by decide))
private theorem step204 : primeLatz 204 = 102 := (primeLatz_even (by decide))
private theorem step210 : primeLatz 210 = 105 := (primeLatz_even (by decide))
private theorem step220 : primeLatz 220 = 110 := (primeLatz_even (by decide))
private theorem step222 : primeLatz 222 = 111 := (primeLatz_even (by decide))
private theorem step224 : primeLatz 224 = 112 := (primeLatz_even (by decide))
private theorem step232 : primeLatz 232 = 116 := (primeLatz_even (by decide))
private theorem step240 : primeLatz 240 = 120 := (primeLatz_even (by decide))
private theorem step242 : primeLatz 242 = 121 := (primeLatz_even (by decide))
private theorem step244 : primeLatz 244 = 122 := (primeLatz_even (by decide))
private theorem step258 : primeLatz 258 = 129 := (primeLatz_even (by decide))
private theorem step268 : primeLatz 268 = 134 := (primeLatz_even (by decide))
private theorem step272 : primeLatz 272 = 136 := (primeLatz_even (by decide))
private theorem step274 : primeLatz 274 = 137 := (primeLatz_even (by decide))
private theorem step276 : primeLatz 276 = 138 := (primeLatz_even (by decide))
private theorem step288 : primeLatz 288 = 144 := (primeLatz_even (by decide))
private theorem step290 : primeLatz 290 = 145 := (primeLatz_even (by decide))
private theorem step292 : primeLatz 292 = 146 := (primeLatz_even (by decide))
private theorem step306 : primeLatz 306 = 153 := (primeLatz_even (by decide))
private theorem step308 : primeLatz 308 = 154 := (primeLatz_even (by decide))
private theorem step320 : primeLatz 320 = 160 := (primeLatz_even (by decide))
private theorem step324 : primeLatz 324 = 162 := (primeLatz_even (by decide))
private theorem step326 : primeLatz 326 = 163 := (primeLatz_even (by decide))
private theorem step328 : primeLatz 328 = 164 := (primeLatz_even (by decide))
private theorem step348 : primeLatz 348 = 174 := (primeLatz_even (by decide))
private theorem step350 : primeLatz 350 = 175 := (primeLatz_even (by decide))
private theorem step372 : primeLatz 372 = 186 := (primeLatz_even (by decide))
private theorem step374 : primeLatz 374 = 187 := (primeLatz_even (by decide))
private theorem step384 : primeLatz 384 = 192 := (primeLatz_even (by decide))
private theorem step394 : primeLatz 394 = 197 := (primeLatz_even (by decide))
private theorem step420 : primeLatz 420 = 210 := (primeLatz_even (by decide))
private theorem step434 : primeLatz 434 = 217 := (primeLatz_even (by decide))
private theorem step448 : primeLatz 448 = 224 := (primeLatz_even (by decide))
private theorem step454 : primeLatz 454 = 227 := (primeLatz_even (by decide))
private theorem step464 : primeLatz 464 = 232 := (primeLatz_even (by decide))
private theorem step482 : primeLatz 482 = 241 := (primeLatz_even (by decide))
private theorem step506 : primeLatz 506 = 253 := (primeLatz_even (by decide))
private theorem step516 : primeLatz 516 = 258 := (primeLatz_even (by decide))
private theorem step536 : primeLatz 536 = 268 := (primeLatz_even (by decide))
private theorem step576 : primeLatz 576 = 288 := (primeLatz_even (by decide))
private theorem step602 : primeLatz 602 = 301 := (primeLatz_even (by decide))
private theorem step616 : primeLatz 616 = 308 := (primeLatz_even (by decide))
private theorem step640 : primeLatz 640 = 320 := (primeLatz_even (by decide))
private theorem step682 : primeLatz 682 = 341 := (primeLatz_even (by decide))
private theorem step706 : primeLatz 706 = 353 := (primeLatz_even (by decide))
private theorem step726 : primeLatz 726 = 363 := (primeLatz_even (by decide))
private theorem step748 : primeLatz 748 = 374 := (primeLatz_even (by decide))
private theorem step768 : primeLatz 768 = 384 := (primeLatz_even (by decide))
private theorem step830 : primeLatz 830 = 415 := (primeLatz_even (by decide))
private theorem step858 : primeLatz 858 = 429 := (primeLatz_even (by decide))
private theorem step866 : primeLatz 866 = 433 := (primeLatz_even (by decide))
private theorem step882 : primeLatz 882 = 441 := (primeLatz_even (by decide))
private theorem step896 : primeLatz 896 = 448 := (primeLatz_even (by decide))
private theorem step908 : primeLatz 908 = 454 := (primeLatz_even (by decide))
private theorem step928 : primeLatz 928 = 464 := (primeLatz_even (by decide))
private theorem step1012 : primeLatz 1012 = 506 := (primeLatz_even (by decide))
private theorem step1042 : primeLatz 1042 = 521 := (primeLatz_even (by decide))
private theorem step1066 : primeLatz 1066 = 533 := (primeLatz_even (by decide))
private theorem step1114 : primeLatz 1114 = 557 := (primeLatz_even (by decide))
private theorem step1130 : primeLatz 1130 = 565 := (primeLatz_even (by decide))
private theorem step1152 : primeLatz 1152 = 576 := (primeLatz_even (by decide))
private theorem step1232 : primeLatz 1232 = 616 := (primeLatz_even (by decide))
private theorem step1390 : primeLatz 1390 = 695 := (primeLatz_even (by decide))
private theorem step1412 : primeLatz 1412 = 706 := (primeLatz_even (by decide))
private theorem step1452 : primeLatz 1452 = 726 := (primeLatz_even (by decide))
private theorem step1482 : primeLatz 1482 = 741 := (primeLatz_even (by decide))
private theorem step1496 : primeLatz 1496 = 748 := (primeLatz_even (by decide))
private theorem step1686 : primeLatz 1686 = 843 := (primeLatz_even (by decide))
private theorem step1706 : primeLatz 1706 = 853 := (primeLatz_even (by decide))
private theorem step1716 : primeLatz 1716 = 858 := (primeLatz_even (by decide))
private theorem step1732 : primeLatz 1732 = 866 := (primeLatz_even (by decide))
private theorem step1764 : primeLatz 1764 = 882 := (primeLatz_even (by decide))
private theorem step1790 : primeLatz 1790 = 895 := (primeLatz_even (by decide))
private theorem step1816 : primeLatz 1816 = 908 := (primeLatz_even (by decide))
private theorem step2132 : primeLatz 2132 = 1066 := (primeLatz_even (by decide))
private theorem step2178 : primeLatz 2178 = 1089 := (primeLatz_even (by decide))
private theorem step2202 : primeLatz 2202 = 1101 := (primeLatz_even (by decide))
private theorem step2228 : primeLatz 2228 = 1114 := (primeLatz_even (by decide))
private theorem step2260 : primeLatz 2260 = 1130 := (primeLatz_even (by decide))
private theorem step2282 : primeLatz 2282 = 1141 := (primeLatz_even (by decide))
private theorem step2304 : primeLatz 2304 = 1152 := (primeLatz_even (by decide))
private theorem step2824 : primeLatz 2824 = 1412 := (primeLatz_even (by decide))
private theorem step2992 : primeLatz 2992 = 1496 := (primeLatz_even (by decide))
private theorem step3412 : primeLatz 3412 = 1706 := (primeLatz_even (by decide))
private theorem step3432 : primeLatz 3432 = 1716 := (primeLatz_even (by decide))
private theorem step3632 : primeLatz 3632 = 1816 := (primeLatz_even (by decide))
private theorem step4370 : primeLatz 4370 = 2185 := (primeLatz_even (by decide))
private theorem step4404 : primeLatz 4404 = 2202 := (primeLatz_even (by decide))
private theorem step4430 : primeLatz 4430 = 2215 := (primeLatz_even (by decide))
private theorem step4456 : primeLatz 4456 = 2228 := (primeLatz_even (by decide))
private theorem step4608 : primeLatz 4608 = 2304 := (primeLatz_even (by decide))
private theorem step8808 : primeLatz 8808 = 4404 := (primeLatz_even (by decide))
private theorem step8912 : primeLatz 8912 = 4456 := (primeLatz_even (by decide))

private theorem finishStep {x y k : ℕ} (hxy : primeLatz x = y)
    (hy : primeLatz^[k] y = 11) : primeLatz^[k + 1] x = 11 := by
  rw [Function.iterate_succ_apply, hxy, hy]

private theorem reach11 : primeLatz^[0] 11 = 11 := rfl
private theorem reach22 : primeLatz^[1] 22 = 11 := finishStep step22 reach11
private theorem reach44 : primeLatz^[2] 44 = 11 := finishStep step44 reach22
private theorem reach88 : primeLatz^[3] 88 = 11 := finishStep step88 reach44
private theorem reach17 : primeLatz^[4] 17 = 11 := finishStep step17 reach88
private theorem reach34 : primeLatz^[5] 34 = 11 := finishStep step34 reach17
private theorem reach68 : primeLatz^[6] 68 = 11 := finishStep step68 reach34
private theorem reach136 : primeLatz^[7] 136 = 11 := finishStep step136 reach68
private theorem reach272 : primeLatz^[8] 272 = 11 := finishStep step272 reach136
private theorem reach61 : primeLatz^[9] 61 = 11 := finishStep step61 reach272
private theorem reach122 : primeLatz^[10] 122 = 11 := finishStep step122 reach61
private theorem reach25 : primeLatz^[11] 25 = 11 := finishStep step25 reach122
private theorem reach50 : primeLatz^[12] 50 = 11 := finishStep step50 reach25
private theorem reach9 : primeLatz^[13] 9 = 11 := finishStep step9 reach50
private theorem reach18 : primeLatz^[14] 18 = 11 := finishStep step18 reach9
private theorem reach36 : primeLatz^[15] 36 = 11 := finishStep step36 reach18
private theorem reach72 : primeLatz^[16] 72 = 11 := finishStep step72 reach36
private theorem reach13 : primeLatz^[17] 13 = 11 := finishStep step13 reach72
private theorem reach26 : primeLatz^[18] 26 = 11 := finishStep step26 reach13
private theorem reach52 : primeLatz^[19] 52 = 11 := finishStep step52 reach26
private theorem reach104 : primeLatz^[20] 104 = 11 := finishStep step104 reach52
private theorem reach21 : primeLatz^[21] 21 = 11 := finishStep step21 reach104
private theorem reach42 : primeLatz^[22] 42 = 11 := finishStep step42 reach21
private theorem reach84 : primeLatz^[23] 84 = 11 := finishStep step84 reach42
private theorem reach168 : primeLatz^[24] 168 = 11 := finishStep step168 reach84
private theorem reach37 : primeLatz^[25] 37 = 11 := finishStep step37 reach168
private theorem reach74 : primeLatz^[26] 74 = 11 := finishStep step74 reach37
private theorem reach15 : primeLatz^[27] 15 = 11 := finishStep step15 reach74
private theorem reach30 : primeLatz^[28] 30 = 11 := finishStep step30 reach15
private theorem reach60 : primeLatz^[29] 60 = 11 := finishStep step60 reach30

/-- The certified return along the orbit containing 11. -/
theorem cycleReturn : primeLatz^[30] 11 = 11 := finishStep step11 reach60

private theorem reach1 : primeLatz^[1] 1 = 11 := finishStep step1 reach11
private theorem reach3 : primeLatz^[19] 3 = 11 := finishStep step3 reach26
private theorem reach5 : primeLatz^[16] 5 = 11 := finishStep step5 reach36
private theorem reach6 : primeLatz^[20] 6 = 11 := finishStep step6 reach3
private theorem reach12 : primeLatz^[21] 12 = 11 := finishStep step12 reach6
private theorem reach24 : primeLatz^[22] 24 = 11 := finishStep step24 reach12
private theorem reach48 : primeLatz^[23] 48 = 11 := finishStep step48 reach24
private theorem reach7 : primeLatz^[24] 7 = 11 := finishStep step7 reach48
private theorem reach14 : primeLatz^[25] 14 = 11 := finishStep step14 reach7
private theorem reach28 : primeLatz^[26] 28 = 11 := finishStep step28 reach14
private theorem reach56 : primeLatz^[27] 56 = 11 := finishStep step56 reach28
private theorem reach112 : primeLatz^[28] 112 = 11 := finishStep step112 reach56
private theorem reach224 : primeLatz^[29] 224 = 11 := finishStep step224 reach112
private theorem reach51 : primeLatz^[30] 51 = 11 := finishStep step51 reach224
private theorem reach102 : primeLatz^[31] 102 = 11 := finishStep step102 reach51
private theorem reach19 : primeLatz^[32] 19 = 11 := finishStep step19 reach102
private theorem reach120 : primeLatz^[30] 120 = 11 := finishStep step120 reach60
private theorem reach23 : primeLatz^[31] 23 = 11 := finishStep step23 reach120
private theorem reach38 : primeLatz^[33] 38 = 11 := finishStep step38 reach19
private theorem reach76 : primeLatz^[34] 76 = 11 := finishStep step76 reach38
private theorem reach152 : primeLatz^[35] 152 = 11 := finishStep step152 reach76
private theorem reach31 : primeLatz^[36] 31 = 11 := finishStep step31 reach152
private theorem reach62 : primeLatz^[37] 62 = 11 := finishStep step62 reach31
private theorem reach124 : primeLatz^[38] 124 = 11 := finishStep step124 reach62
private theorem reach27 : primeLatz^[39] 27 = 11 := finishStep step27 reach124
private theorem reach96 : primeLatz^[24] 96 = 11 := finishStep step96 reach48
private theorem reach192 : primeLatz^[25] 192 = 11 := finishStep step192 reach96
private theorem reach384 : primeLatz^[26] 384 = 11 := finishStep step384 reach192
private theorem reach768 : primeLatz^[27] 768 = 11 := finishStep step768 reach384
private theorem reach187 : primeLatz^[28] 187 = 11 := finishStep step187 reach768
private theorem reach374 : primeLatz^[29] 374 = 11 := finishStep step374 reach187
private theorem reach748 : primeLatz^[30] 748 = 11 := finishStep step748 reach374
private theorem reach1496 : primeLatz^[31] 1496 = 11 := finishStep step1496 reach748
private theorem reach2992 : primeLatz^[32] 2992 = 11 := finishStep step2992 reach1496
private theorem reach741 : primeLatz^[33] 741 = 11 := finishStep step741 reach2992
private theorem reach1482 : primeLatz^[34] 1482 = 11 := finishStep step1482 reach741
private theorem reach363 : primeLatz^[35] 363 = 11 := finishStep step363 reach1482
private theorem reach726 : primeLatz^[36] 726 = 11 := finishStep step726 reach363
private theorem reach175 : primeLatz^[37] 175 = 11 := finishStep step175 reach726
private theorem reach350 : primeLatz^[38] 350 = 11 := finishStep step350 reach175
private theorem reach81 : primeLatz^[39] 81 = 11 := finishStep step81 reach350
private theorem reach162 : primeLatz^[40] 162 = 11 := finishStep step162 reach81
private theorem reach324 : primeLatz^[41] 324 = 11 := finishStep step324 reach162
private theorem reach73 : primeLatz^[42] 73 = 11 := finishStep step73 reach324
private theorem reach146 : primeLatz^[43] 146 = 11 := finishStep step146 reach73
private theorem reach292 : primeLatz^[44] 292 = 11 := finishStep step292 reach146
private theorem reach69 : primeLatz^[45] 69 = 11 := finishStep step69 reach292
private theorem reach138 : primeLatz^[46] 138 = 11 := finishStep step138 reach69
private theorem reach29 : primeLatz^[47] 29 = 11 := finishStep step29 reach138
private theorem reach46 : primeLatz^[32] 46 = 11 := finishStep step46 reach23
private theorem reach92 : primeLatz^[33] 92 = 11 := finishStep step92 reach46
private theorem reach184 : primeLatz^[34] 184 = 11 := finishStep step184 reach92
private theorem reach41 : primeLatz^[35] 41 = 11 := finishStep step41 reach184
private theorem reach82 : primeLatz^[36] 82 = 11 := finishStep step82 reach41
private theorem reach164 : primeLatz^[37] 164 = 11 := finishStep step164 reach82
private theorem reach328 : primeLatz^[38] 328 = 11 := finishStep step328 reach164
private theorem reach77 : primeLatz^[39] 77 = 11 := finishStep step77 reach328
private theorem reach154 : primeLatz^[40] 154 = 11 := finishStep step154 reach77
private theorem reach33 : primeLatz^[41] 33 = 11 := finishStep step33 reach154
private theorem reach58 : primeLatz^[48] 58 = 11 := finishStep step58 reach29
private theorem reach116 : primeLatz^[49] 116 = 11 := finishStep step116 reach58
private theorem reach232 : primeLatz^[50] 232 = 11 := finishStep step232 reach116
private theorem reach464 : primeLatz^[51] 464 = 11 := finishStep step464 reach232
private theorem reach928 : primeLatz^[52] 928 = 11 := finishStep step928 reach464
private theorem reach227 : primeLatz^[53] 227 = 11 := finishStep step227 reach928
private theorem reach454 : primeLatz^[54] 454 = 11 := finishStep step454 reach227
private theorem reach908 : primeLatz^[55] 908 = 11 := finishStep step908 reach454
private theorem reach1816 : primeLatz^[56] 1816 = 11 := finishStep step1816 reach908
private theorem reach3632 : primeLatz^[57] 3632 = 11 := finishStep step3632 reach1816
private theorem reach895 : primeLatz^[58] 895 = 11 := finishStep step895 reach3632
private theorem reach1790 : primeLatz^[59] 1790 = 11 := finishStep step1790 reach895
private theorem reach441 : primeLatz^[60] 441 = 11 := finishStep step441 reach1790
private theorem reach882 : primeLatz^[61] 882 = 11 := finishStep step882 reach441
private theorem reach1764 : primeLatz^[62] 1764 = 11 := finishStep step1764 reach882
private theorem reach433 : primeLatz^[63] 433 = 11 := finishStep step433 reach1764
private theorem reach866 : primeLatz^[64] 866 = 11 := finishStep step866 reach433
private theorem reach1732 : primeLatz^[65] 1732 = 11 := finishStep step1732 reach866
private theorem reach429 : primeLatz^[66] 429 = 11 := finishStep step429 reach1732
private theorem reach858 : primeLatz^[67] 858 = 11 := finishStep step858 reach429
private theorem reach1716 : primeLatz^[68] 1716 = 11 := finishStep step1716 reach858
private theorem reach3432 : primeLatz^[69] 3432 = 11 := finishStep step3432 reach1716
private theorem reach853 : primeLatz^[70] 853 = 11 := finishStep step853 reach3432
private theorem reach1706 : primeLatz^[71] 1706 = 11 := finishStep step1706 reach853
private theorem reach3412 : primeLatz^[72] 3412 = 11 := finishStep step3412 reach1706
private theorem reach843 : primeLatz^[73] 843 = 11 := finishStep step843 reach3412
private theorem reach1686 : primeLatz^[74] 1686 = 11 := finishStep step1686 reach843
private theorem reach415 : primeLatz^[75] 415 = 11 := finishStep step415 reach1686
private theorem reach830 : primeLatz^[76] 830 = 11 := finishStep step830 reach415
private theorem reach197 : primeLatz^[77] 197 = 11 := finishStep step197 reach830
private theorem reach394 : primeLatz^[78] 394 = 11 := finishStep step394 reach197
private theorem reach93 : primeLatz^[79] 93 = 11 := finishStep step93 reach394
private theorem reach186 : primeLatz^[80] 186 = 11 := finishStep step186 reach93
private theorem reach372 : primeLatz^[81] 372 = 11 := finishStep step372 reach186
private theorem reach85 : primeLatz^[82] 85 = 11 := finishStep step85 reach372
private theorem reach170 : primeLatz^[83] 170 = 11 := finishStep step170 reach85
private theorem reach39 : primeLatz^[84] 39 = 11 := finishStep step39 reach170
private theorem reach78 : primeLatz^[85] 78 = 11 := finishStep step78 reach39
private theorem reach156 : primeLatz^[86] 156 = 11 := finishStep step156 reach78
private theorem reach35 : primeLatz^[87] 35 = 11 := finishStep step35 reach156
private theorem reach448 : primeLatz^[30] 448 = 11 := finishStep step448 reach224
private theorem reach896 : primeLatz^[31] 896 = 11 := finishStep step896 reach448
private theorem reach217 : primeLatz^[32] 217 = 11 := finishStep step217 reach896
private theorem reach434 : primeLatz^[33] 434 = 11 := finishStep step434 reach217
private theorem reach105 : primeLatz^[34] 105 = 11 := finishStep step105 reach434
private theorem reach210 : primeLatz^[35] 210 = 11 := finishStep step210 reach105
private theorem reach420 : primeLatz^[36] 420 = 11 := finishStep step420 reach210
private theorem reach101 : primeLatz^[37] 101 = 11 := finishStep step101 reach420
private theorem reach202 : primeLatz^[38] 202 = 11 := finishStep step202 reach101
private theorem reach43 : primeLatz^[39] 43 = 11 := finishStep step43 reach202
private theorem reach204 : primeLatz^[32] 204 = 11 := finishStep step204 reach102
private theorem reach45 : primeLatz^[33] 45 = 11 := finishStep step45 reach204
private theorem reach308 : primeLatz^[41] 308 = 11 := finishStep step308 reach154
private theorem reach616 : primeLatz^[42] 616 = 11 := finishStep step616 reach308
private theorem reach1232 : primeLatz^[43] 1232 = 11 := finishStep step1232 reach616
private theorem reach301 : primeLatz^[44] 301 = 11 := finishStep step301 reach1232
private theorem reach602 : primeLatz^[45] 602 = 11 := finishStep step602 reach301
private theorem reach145 : primeLatz^[46] 145 = 11 := finishStep step145 reach602
private theorem reach290 : primeLatz^[47] 290 = 11 := finishStep step290 reach145
private theorem reach67 : primeLatz^[48] 67 = 11 := finishStep step67 reach290
private theorem reach134 : primeLatz^[49] 134 = 11 := finishStep step134 reach67
private theorem reach268 : primeLatz^[50] 268 = 11 := finishStep step268 reach134
private theorem reach536 : primeLatz^[51] 536 = 11 := finishStep step536 reach268
private theorem reach129 : primeLatz^[52] 129 = 11 := finishStep step129 reach536
private theorem reach258 : primeLatz^[53] 258 = 11 := finishStep step258 reach129
private theorem reach516 : primeLatz^[54] 516 = 11 := finishStep step516 reach258
private theorem reach121 : primeLatz^[55] 121 = 11 := finishStep step121 reach516
private theorem reach242 : primeLatz^[56] 242 = 11 := finishStep step242 reach121
private theorem reach55 : primeLatz^[57] 55 = 11 := finishStep step55 reach242
private theorem reach110 : primeLatz^[58] 110 = 11 := finishStep step110 reach55
private theorem reach220 : primeLatz^[59] 220 = 11 := finishStep step220 reach110
private theorem reach47 : primeLatz^[60] 47 = 11 := finishStep step47 reach220
private theorem reach144 : primeLatz^[17] 144 = 11 := finishStep step144 reach72
private theorem reach288 : primeLatz^[18] 288 = 11 := finishStep step288 reach144
private theorem reach576 : primeLatz^[19] 576 = 11 := finishStep step576 reach288
private theorem reach1152 : primeLatz^[20] 1152 = 11 := finishStep step1152 reach576
private theorem reach2304 : primeLatz^[21] 2304 = 11 := finishStep step2304 reach1152
private theorem reach4608 : primeLatz^[22] 4608 = 11 := finishStep step4608 reach2304
private theorem reach1141 : primeLatz^[23] 1141 = 11 := finishStep step1141 reach4608
private theorem reach2282 : primeLatz^[24] 2282 = 11 := finishStep step2282 reach1141
private theorem reach565 : primeLatz^[25] 565 = 11 := finishStep step565 reach2282
private theorem reach1130 : primeLatz^[26] 1130 = 11 := finishStep step1130 reach565
private theorem reach2260 : primeLatz^[27] 2260 = 11 := finishStep step2260 reach1130
private theorem reach557 : primeLatz^[28] 557 = 11 := finishStep step557 reach2260
private theorem reach1114 : primeLatz^[29] 1114 = 11 := finishStep step1114 reach557
private theorem reach2228 : primeLatz^[30] 2228 = 11 := finishStep step2228 reach1114
private theorem reach4456 : primeLatz^[31] 4456 = 11 := finishStep step4456 reach2228
private theorem reach8912 : primeLatz^[32] 8912 = 11 := finishStep step8912 reach4456
private theorem reach2215 : primeLatz^[33] 2215 = 11 := finishStep step2215 reach8912
private theorem reach4430 : primeLatz^[34] 4430 = 11 := finishStep step4430 reach2215
private theorem reach1101 : primeLatz^[35] 1101 = 11 := finishStep step1101 reach4430
private theorem reach2202 : primeLatz^[36] 2202 = 11 := finishStep step2202 reach1101
private theorem reach4404 : primeLatz^[37] 4404 = 11 := finishStep step4404 reach2202
private theorem reach8808 : primeLatz^[38] 8808 = 11 := finishStep step8808 reach4404
private theorem reach2185 : primeLatz^[39] 2185 = 11 := finishStep step2185 reach8808
private theorem reach4370 : primeLatz^[40] 4370 = 11 := finishStep step4370 reach2185
private theorem reach1089 : primeLatz^[41] 1089 = 11 := finishStep step1089 reach4370
private theorem reach2178 : primeLatz^[42] 2178 = 11 := finishStep step2178 reach1089
private theorem reach533 : primeLatz^[43] 533 = 11 := finishStep step533 reach2178
private theorem reach1066 : primeLatz^[44] 1066 = 11 := finishStep step1066 reach533
private theorem reach2132 : primeLatz^[45] 2132 = 11 := finishStep step2132 reach1066
private theorem reach521 : primeLatz^[46] 521 = 11 := finishStep step521 reach2132
private theorem reach1042 : primeLatz^[47] 1042 = 11 := finishStep step1042 reach521
private theorem reach253 : primeLatz^[48] 253 = 11 := finishStep step253 reach1042
private theorem reach506 : primeLatz^[49] 506 = 11 := finishStep step506 reach253
private theorem reach1012 : primeLatz^[50] 1012 = 11 := finishStep step1012 reach506
private theorem reach241 : primeLatz^[51] 241 = 11 := finishStep step241 reach1012
private theorem reach482 : primeLatz^[52] 482 = 11 := finishStep step482 reach241
private theorem reach111 : primeLatz^[53] 111 = 11 := finishStep step111 reach482
private theorem reach222 : primeLatz^[54] 222 = 11 := finishStep step222 reach111
private theorem reach49 : primeLatz^[55] 49 = 11 := finishStep step49 reach222
private theorem reach240 : primeLatz^[31] 240 = 11 := finishStep step240 reach120
private theorem reach53 : primeLatz^[32] 53 = 11 := finishStep step53 reach240
private theorem reach244 : primeLatz^[11] 244 = 11 := finishStep step244 reach122
private theorem reach57 : primeLatz^[12] 57 = 11 := finishStep step57 reach244
private theorem reach59 : primeLatz^[54] 59 = 11 := finishStep step59 reach258
private theorem reach137 : primeLatz^[20] 137 = 11 := finishStep step137 reach576
private theorem reach274 : primeLatz^[21] 274 = 11 := finishStep step274 reach137
private theorem reach63 : primeLatz^[22] 63 = 11 := finishStep step63 reach274
private theorem reach276 : primeLatz^[47] 276 = 11 := finishStep step276 reach138
private theorem reach65 : primeLatz^[48] 65 = 11 := finishStep step65 reach276
private theorem reach10 : primeLatz^[17] 10 = 11 := finishStep step10 reach5
private theorem reach20 : primeLatz^[18] 20 = 11 := finishStep step20 reach10
private theorem reach40 : primeLatz^[19] 40 = 11 := finishStep step40 reach20
private theorem reach80 : primeLatz^[20] 80 = 11 := finishStep step80 reach40
private theorem reach160 : primeLatz^[21] 160 = 11 := finishStep step160 reach80
private theorem reach320 : primeLatz^[22] 320 = 11 := finishStep step320 reach160
private theorem reach640 : primeLatz^[23] 640 = 11 := finishStep step640 reach320
private theorem reach153 : primeLatz^[24] 153 = 11 := finishStep step153 reach640
private theorem reach306 : primeLatz^[25] 306 = 11 := finishStep step306 reach153
private theorem reach71 : primeLatz^[26] 71 = 11 := finishStep step71 reach306
private theorem reach1452 : primeLatz^[37] 1452 = 11 := finishStep step1452 reach726
private theorem reach353 : primeLatz^[38] 353 = 11 := finishStep step353 reach1452
private theorem reach706 : primeLatz^[39] 706 = 11 := finishStep step706 reach353
private theorem reach1412 : primeLatz^[40] 1412 = 11 := finishStep step1412 reach706
private theorem reach2824 : primeLatz^[41] 2824 = 11 := finishStep step2824 reach1412
private theorem reach695 : primeLatz^[42] 695 = 11 := finishStep step695 reach2824
private theorem reach1390 : primeLatz^[43] 1390 = 11 := finishStep step1390 reach695
private theorem reach341 : primeLatz^[44] 341 = 11 := finishStep step341 reach1390
private theorem reach682 : primeLatz^[45] 682 = 11 := finishStep step682 reach341
private theorem reach163 : primeLatz^[46] 163 = 11 := finishStep step163 reach682
private theorem reach326 : primeLatz^[47] 326 = 11 := finishStep step326 reach163
private theorem reach75 : primeLatz^[48] 75 = 11 := finishStep step75 reach326
private theorem reach87 : primeLatz^[30] 87 = 11 := finishStep step87 reach374
private theorem reach174 : primeLatz^[31] 174 = 11 := finishStep step174 reach87
private theorem reach348 : primeLatz^[32] 348 = 11 := finishStep step348 reach174
private theorem reach79 : primeLatz^[33] 79 = 11 := finishStep step79 reach348

private theorem smallOddReach (n : ℕ) (hn : n ≤ 81) (ho : n % 2 = 1) :
    ∃ k : ℕ, primeLatz^[k] n = 11 := by
  have hl : 1 ≤ n := by omega
  interval_cases n <;> try omega
  · exact ⟨1, reach1⟩
  · exact ⟨19, reach3⟩
  · exact ⟨16, reach5⟩
  · exact ⟨24, reach7⟩
  · exact ⟨13, reach9⟩
  · exact ⟨0, reach11⟩
  · exact ⟨17, reach13⟩
  · exact ⟨27, reach15⟩
  · exact ⟨4, reach17⟩
  · exact ⟨32, reach19⟩
  · exact ⟨21, reach21⟩
  · exact ⟨31, reach23⟩
  · exact ⟨11, reach25⟩
  · exact ⟨39, reach27⟩
  · exact ⟨47, reach29⟩
  · exact ⟨36, reach31⟩
  · exact ⟨41, reach33⟩
  · exact ⟨87, reach35⟩
  · exact ⟨25, reach37⟩
  · exact ⟨84, reach39⟩
  · exact ⟨35, reach41⟩
  · exact ⟨39, reach43⟩
  · exact ⟨33, reach45⟩
  · exact ⟨60, reach47⟩
  · exact ⟨55, reach49⟩
  · exact ⟨30, reach51⟩
  · exact ⟨32, reach53⟩
  · exact ⟨57, reach55⟩
  · exact ⟨12, reach57⟩
  · exact ⟨54, reach59⟩
  · exact ⟨9, reach61⟩
  · exact ⟨22, reach63⟩
  · exact ⟨48, reach65⟩
  · exact ⟨48, reach67⟩
  · exact ⟨45, reach69⟩
  · exact ⟨26, reach71⟩
  · exact ⟨42, reach73⟩
  · exact ⟨48, reach75⟩
  · exact ⟨39, reach77⟩
  · exact ⟨33, reach79⟩
  · exact ⟨39, reach81⟩

private theorem stripTwos (r m : ℕ) : primeLatz^[r] (2 ^ r * m) = m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    have h : primeLatz (2 ^ (r + 1) * m) = 2 ^ r * m := by
      rw [pow_succ', mul_assoc, primeLatz_even (by omega)]
      omega
    rw [h, ih]

private theorem repeat_of_reach {n k : ℕ} (h : primeLatz^[k] n = 11) :
    ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n := by
  refine ⟨k, 30 + k, by omega, ?_⟩
  rw [Function.iterate_add_apply, h, cycleReturn]

/-- Every positive seed with an odd core at most 81 reaches the certified cycle. -/
theorem smallOddCore (r m : ℕ) (hm : m ≤ 81) (ho : m % 2 = 1) :
    ∃ k : ℕ, primeLatz^[k] (2 ^ r * m) = 11 := by
  obtain ⟨k, hk⟩ := smallOddReach m hm ho
  exact ⟨k + r, by rw [Function.iterate_add_apply, stripTwos, hk]⟩

/-- Remaining odd seeds congruent to 1 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, 81 < n → n % 4 = 1 →
  ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n

/-- Remaining odd seeds congruent to 3 modulo 4. -/
def H2 : Prop := ∀ n : ℕ, 81 < n → n % 4 = 3 →
  ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174221.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨0, 1, by decide, (primeLatz_even (n := 0) (by decide)).symm⟩
    by_cases he : n % 2 = 0
    · obtain ⟨i, j, hij, h⟩ := ih (n / 2) (by omega)
      refine ⟨i + 1, j + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply, primeLatz_even he] using h
    · by_cases hs : n ≤ 81
      · obtain ⟨k, hk⟩ := smallOddReach n hs (by omega)
        exact repeat_of_reach hk
      · by_cases h4 : n % 4 = 1
        · exact h1 n (by omega) h4
        · exact h2 n (by omega) (by omega)

end OMA.R_oeis_a174221_R1
