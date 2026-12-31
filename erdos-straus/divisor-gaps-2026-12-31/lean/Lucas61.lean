import Records
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
namespace Records.Input61
set_option maxHeartbeats 10000000
theorem node0 : Nat.Prime 650135715841 := by
  apply lucas_primality _ 11
  · change (11 : ZMod 650135715841) ^ 650135715840 = 1
    reduce_mod_char
  intro q hq h
  rw [show 650135715841-1=2^14*3^2*5^1*13^1*29^1*2339^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 325067857920 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 216711905280 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 130027143168 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 50010439680 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 22418472960 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2339)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (11 : ZMod 650135715841) ^ 277954560 ≠ 1
    reduce_mod_char
    decide
theorem node1 : Nat.Prime 64719163 := by
  apply lucas_primality _ 3
  · change (3 : ZMod 64719163) ^ 64719162 = 1
    reduce_mod_char
  intro q hq h
  rw [show 64719163-1=2^1*3^6*44389^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with ((h|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 64719163) ^ 32359581 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 64719163) ^ 21573054 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 44389)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 64719163) ^ 1458 ≠ 1
    reduce_mod_char
    decide
theorem node2 : Nat.Prime 30736683768613 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 30736683768613) ^ 30736683768612 = 1
    reduce_mod_char
  intro q hq h
  rw [show 30736683768613-1=2^2*3^1*19^1*2083^1*64719163^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with ((((h|h)|h)|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 30736683768613) ^ 15368341884306 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 30736683768613) ^ 10245561256204 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 30736683768613) ^ 1617720198348 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2083)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 30736683768613) ^ 14755969164 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq node1).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 30736683768613) ^ 474924 ≠ 1
    reduce_mod_char
    decide
theorem node3 : Nat.Prime 4624215518105544101288501614621 := by
  apply lucas_primality _ 10
  · change (10 : ZMod 4624215518105544101288501614621) ^ 4624215518105544101288501614620 = 1
    reduce_mod_char
  intro q hq h
  rw [show 4624215518105544101288501614621-1=2^2*3^1*5^1*17^1*29^1*879287^1*5784319^1*30736683768613^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 2312107759052772050644250807310 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 1541405172701848033762833871540 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 924843103621108820257700322924 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 272012677535620241252264800860 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 159455707520880831078913848780 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 879287)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 5259051388347085879000260 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5784319)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 799439919912014551978980 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq node2).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (10 : ZMod 4624215518105544101288501614621) ^ 150446142886357740 ≠ 1
    reduce_mod_char
    decide
theorem node4 : Nat.Prime 3239979430189520530427559293634903800824135461044950891 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 3239979430189520530427559293634903800824135461044950890 = 1
    reduce_mod_char
  intro q hq h
  rw [show 3239979430189520530427559293634903800824135461044950891-1=2^1*3^2*5^1*279641^1*42821^1*650135715841^1*4624215518105544101288501614621^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 1619989715094760265213779646817451900412067730522475445 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 1079993143396506843475853097878301266941378487014983630 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 647995886037904106085511858726980760164827092208990178 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 279641)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 11586210284577442257850455740162936768299839655290 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 42821)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 75663329445587924859941600934936218229937074357090 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq node0).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 4983543206818534332471139383608044943677290 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq node3).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (2 : ZMod 3239979430189520530427559293634903800824135461044950891) ^ 700654936497613849935090 ≠ 1
    reduce_mod_char
    decide
theorem prime : Nat.Prime p := by
  unfold p
  apply lucas_primality _ 7
  · change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 4404453957235075725227467524241637306070736338828194600832528 = 1
    reduce_mod_char
  intro q hq h
  rw [show 4404453957235075725227467524241637306070736338828194600832529-1=2^4*3^1*127^1*223^1*3239979430189520530427559293634903800824135461044950891^1 by decide] at h
  simp only [hq.dvd_mul] at h
  rcases h with ((((h|h)|h)|h)|h)
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 2202226978617537862613733762120818653035368169414097300416264 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 1468151319078358575075822508080545768690245446276064866944176 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 34680739820748627757696594679068010284021545975025154337264 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 19750914606435317153486401453998373569823929770530020631536 ≠ 1
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq node4).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (7 : ZMod 4404453957235075725227467524241637306070736338828194600832529) ^ 1359408 ≠ 1
    reduce_mod_char
    decide
#print axioms prime
end Records.Input61

namespace Records.Input61
theorem least : Offset.Least p 7 := by
  unfold p
  refine ⟨by decide,by decide,by norm_num,?_⟩
  intro n np hn
  by_contra! h
  interval_cases n <;> norm_num at hn
#print axioms least
end Records.Input61
