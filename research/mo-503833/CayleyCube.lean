import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate

namespace OMA.BooleLift
open Polynomial

private theorem diagonal_step {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (a b : K[X]) :
    (a^2-b^2) + C i*(a*b) = (a-C i*b)^2 ∧
    (a^2-b^2) - C i*(a*b) = (a+C i*b)^2 := by
  have hI : (C i)^2 = (-1 : K[X]) := by rw [← map_pow,hi,map_neg,map_one]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  constructor
  · calc
      _ = a^2 + (C i)^2*b^2+C i*(a*b)-3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring
  · calc
      _ = a^2 + (C i)^2*b^2-C i*(a*b)+3*(C i*(a*b)) := by rw [hI,h3]; ring
      _ = _ := by ring

theorem cayley_cube {K : Type*} [Field K] [CharP K 3] (i : K) (hi : i^2 = -1)
    (k W : ℕ) (he : 2^(2*k+1)+1=3*W) :
    let q := (fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2))^[2*k+1] (X,1)
    C (2*i)*(q.1-X*q.2) = ((X+C i)^W-(X-C i)^W)^3 := by
  let T := fun q : K[X] × K[X] => (q.1^2-q.2^2,q.1*q.2)
  let Q := fun t : ℕ => T^[t] (X,1)
  have step (n : ℕ) : Q (n+1) = T (Q n) := Function.iterate_succ_apply' T n _
  have plus (n : ℕ) : (Q (n+1)).1+C i*(Q (n+1)).2=((Q n).1-C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).1
  have minus (n : ℕ) : (Q (n+1)).1-C i*(Q (n+1)).2=((Q n).1+C i*(Q n).2)^2 := by
    rw [step]; exact (diagonal_step i hi _ _).2
  have odd (t : ℕ) :
      (Q (2*t+1)).1+C i*(Q (2*t+1)).2=(X-C i)^(2^(2*t+1)) ∧
      (Q (2*t+1)).1-C i*(Q (2*t+1)).2=(X+C i)^(2^(2*t+1)) := by
    induction t with
    | zero =>
      change (Q (0+1)).1+C i*(Q (0+1)).2=_ ∧ (Q (0+1)).1-C i*(Q (0+1)).2=_
      rw [plus,minus]
      simp [Q]
    | succ t ih =>
      rw [show 2*(t+1)+1=(2*t+1)+1+1 by omega,plus (2*t+1+1),minus (2*t+1),
        minus (2*t+1+1),plus (2*t+1),ih.1,ih.2]
      simp only [pow_succ (2:ℕ) (2*t+1+1),pow_succ (2:ℕ) (2*t+1),pow_mul, and_self]
  have h3 : (3:K[X])=0 := CharP.cast_eq_zero _ 3
  change C (2*i)*((Q (2*k+1)).1-X*(Q (2*k+1)).2)=_
  have c2 : C (2*i) = (2:K[X])*C i := by rw [map_mul,show (2:K)=1+1 by ring,map_add,map_one]; ring
  calc
    _ = (X+C i)*((Q (2*k+1)).1-C i*(Q (2*k+1)).2) -
        (X-C i)*((Q (2*k+1)).1+C i*(Q (2*k+1)).2) := by rw [c2]; ring
    _ = (X+C i)^(2^(2*k+1)+1)-(X-C i)^(2^(2*k+1)+1) := by rw [(odd k).1,(odd k).2]; ring
    _ = ((X+C i)^W)^3-((X-C i)^W)^3 := by rw [he,Nat.mul_comm 3 W]; simp only [pow_mul]
    _ = _ := by
      let a := (X+C i)^W
      let b := (X-C i)^W
      change a^3-b^3=(a-b)^3
      calc
        _ = a^3-b^3-3*a*b*(a-b) := by rw [h3]; ring
        _ = _ := by ring
end OMA.BooleLift
