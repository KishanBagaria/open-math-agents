import Mathlib.Algebra.CharP.Two
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.Count

namespace OMA.PeriodWords

variable {R : Type*} [CommRing R] [CharP R 2]

def squareMap (x : R) : R := x^2
def plusMap (x : R) : R := x^2+x

lemma squares_commute : Function.Commute (squareMap (R:=R)) plusMap := by
  intro x
  change (x^2+x)^2=(x^2)^2+x^2
  exact CharTwo.add_sq _ _

/-- A true digit is branch one; a false digit is branch two. -/
def wordMap : List Bool → R → R
  | [],x => x
  | true :: w,x => wordMap w (plusMap x)
  | false :: w,x => wordMap w (squareMap x)

/-- Reduction modulo 2 removes all dependence on the ordering of the digits. -/
theorem word_operator (w : List Bool) (x : R) :
    wordMap w x = squareMap^[w.count false] (plusMap^[w.count true] x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | true => simp only [wordMap,ih,List.count_cons_self,List.count_cons_of_ne (by decide : true≠false),Function.iterate_succ_apply]
    | false =>
      simp only [wordMap,ih,List.count_cons_self,List.count_cons_of_ne (by decide : false≠true),Function.iterate_succ_apply]
      rw [(squares_commute.iterate_right _).eq]

end OMA.PeriodWords
