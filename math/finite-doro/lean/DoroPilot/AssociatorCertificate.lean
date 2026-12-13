import DoroPilot.CanonicalTriality

/-!
# Equational certificates for the associator of a commuting generator

The following equational proof was found with Prover9 and expanded by prooftrans.
Regenerate it with `python3 scripts/regenerate_associator.py` (LADR 2009-11A).
Each step is an ordinary Lean equality, obtained by substitution, symmetry, transitivity,
or congruence. The six endpoints used by the mathematical argument are collected at the end.
-/

namespace Doro.AssociatorCertificate

set_option linter.unusedSectionVars false

variable {L : Type*} [MoufangLoop L]

structure Inputs (L : Type*) [MoufangLoop L] where
  c : L
  a : L
  b : L
  d : L
  comm : ∀ x, c * x = x * c
  medialLeft : ∀ x y, (c * c) * (x * y) = (c * x) * (c * y)
  medialMixed : ∀ x y, (x * x) * (c * y) = (x * c) * (x * y)
  assoc : (c * (a * b)) * d = (c * a) * b

variable (q : Inputs L)
include q

private theorem leftAlt (x y : L) : (x * x) * y = x * (x * y) := by
  simpa only [Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_left x 1 y

private theorem rightAlt (x y : L) : (x * y) * y = x * (y * y) := by
  simpa only [Loop.one_mul, Loop.mul_one] using MoufangLoop.moufang_right y 1 x

private theorem s1 (v0 v1 : L) :
    (q.c * (q.c * (v0 * v1))) = ((q.c * v0) * (q.c * v1)) :=
  (leftAlt q q.c (v0 * v1)).symm.trans (q.medialLeft v0 v1)

private theorem s2 (v0 v1 : L) :
    (v0 * (v0 * (q.c * v1))) = ((v0 * q.c) * (v0 * v1)) :=
  (leftAlt q v0 (q.c * v1)).symm.trans (q.medialMixed v0 v1)

private theorem s3 (v0 v1 v2 : L) :
    ((v0 * (v1 * v0)) * v2) = (v0 * (v1 * (v0 * v2))) :=
  (congrArg (fun slot : L => (slot * v2)) (MoufangLoop.flexible v0 v1)).symm.trans
      (MoufangLoop.moufang_left v0 v1 v2)

private theorem s4 (v0 v1 v2 : L) :
    (v0 * ((v1 * v2) * v0)) = ((v0 * v1) * (v2 * v0)) :=
  (MoufangLoop.flexible v0 (v1 * v2)).symm.trans ((MoufangLoop.moufang v0 v1 v2).symm)

private theorem s5 (v100 : L) :
    ((loopInv v100) * v100) = (1 : L) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (Loop.mul_one v100)).symm.trans
      (loopInv_mul_cancel_left v100 (1 : L))

private theorem s6 (v100 : L) :
    (v100 * (loopInv v100)) = (1 : L) :=
  (congrArg (fun slot : L => (v100 * slot)) (Loop.mul_one (loopInv v100))).symm.trans
      (mul_loopInv_cancel_left v100 (1 : L))

private theorem s7 (v0 v1 v101 : L) :
    (((loopInv v1) * (loopInv v0)) * ((v0 * v1) * v101)) = v101 :=
  (congrArg (fun slot : L => (slot * ((v0 * v1) * v101))) (loopInv_mul_rev v0 v1)).symm.trans
      (loopInv_mul_cancel_left (v0 * v1) v101)

private theorem s8 (v0 v1 v100 : L) :
    ((v100 * (v0 * v1)) * ((loopInv v1) * (loopInv v0))) = v100 :=
  (congrArg (fun slot : L => ((v100 * (v0 * v1)) * slot)) (loopInv_mul_rev v0 v1)).symm.trans
      (mul_loopInv_cancel_right v100 (v0 * v1))

private theorem s9 (v0 v1 v100 : L) :
    ((v100 * ((loopInv v1) * (loopInv v0))) * (v0 * v1)) = v100 :=
  (congrArg (fun slot : L => ((v100 * slot) * (v0 * v1))) (loopInv_mul_rev v0 v1)).symm.trans
      (loopInv_mul_cancel_right v100 (v0 * v1))

private theorem s10 (v0 v1 v102 : L) :
    ((v1 * v102) * (v0 * v1)) = ((loopInv v0) * ((v0 * v1) * (v102 * (v0 * v1)))) :=
  (congrArg (fun slot : L => ((slot * v102) * (v0 * v1))) (loopInv_mul_cancel_left v0
      v1)).symm.trans (MoufangLoop.moufang_right (v0 * v1) v102 (loopInv v0))

private theorem s11 (v0 v2 v101 : L) :
    ((v0 * (v101 * (v2 * v101))) * (loopInv v101)) = ((v0 * v101) * v2) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (MoufangLoop.moufang_right v101 v2
      v0)).symm.trans (mul_loopInv_cancel_right ((v0 * v101) * v2) v101)

private theorem s12 (v0 v1 v102 : L) :
    ((v0 * v102) * (loopInv v1)) = ((v0 * v1) * ((loopInv v1) * (v102 * (loopInv v1)))) :=
  (congrArg (fun slot : L => ((slot * v102) * (loopInv v1))) (mul_loopInv_cancel_right v0
      v1)).symm.trans (MoufangLoop.moufang_right (loopInv v1) v102 (v0 * v1))

private theorem s13 (v0 v101 v102 : L) :
    ((v0 * v102) * v101) = ((v0 * (loopInv v101)) * (v101 * (v102 * v101))) :=
  (congrArg (fun slot : L => ((slot * v102) * v101)) (loopInv_mul_cancel_right v0
      v101)).symm.trans (MoufangLoop.moufang_right v101 v102 (v0 * (loopInv v101)))

private theorem s14 (v1 v100 : L) :
    (v1 * v100) = (v100 * (((loopInv v100) * v1) * v100)) :=
  (congrArg (fun slot : L => (slot * v100)) (mul_loopInv_cancel_left v100 v1)).symm.trans
      (MoufangLoop.flexible v100 ((loopInv v100) * v1))

private theorem s15 (v0 v1 : L) :
    (v0 * (v0 * v1)) = ((v0 * v1) * ((loopInv v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * (v0 * v1))) (mul_loopInv_cancel_right v0 v1)).symm.trans
      (MoufangLoop.flexible (v0 * v1) (loopInv v1))

private theorem s16 (v0 v101 : L) :
    (v0 * (v0 * (loopInv v101))) = ((v0 * (loopInv v101)) * (v101 * (v0 * (loopInv v101)))) :=
  (congrArg (fun slot : L => (slot * (v0 * (loopInv v101)))) (loopInv_mul_cancel_right v0
      v101)).symm.trans (MoufangLoop.flexible (v0 * (loopInv v101)) v101)

private theorem s17 (v1 v101 v102 : L) :
    (((v101 * (v1 * v101)) * v102) * v101) = ((v101 * v1) * (v101 * (v102 * v101))) :=
  (congrArg (fun slot : L => ((slot * v102) * v101)) (MoufangLoop.flexible v101 v1)).symm.trans
      (MoufangLoop.moufang_right v101 v102 (v101 * v1))

private theorem s18 (v0 v1 v2 : L) :
    ((v0 * (v1 * (v0 * v2))) * v0) = ((v0 * v1) * (v0 * (v2 * v0))) :=
  (congrArg (fun slot : L => (slot * v0)) (s3 q v0 v1 v2)).symm.trans (s17 q v1 v0 v2)

private theorem s19 (v0 v1 v2 : L) :
    (v0 * ((v1 * (v0 * v2)) * v0)) = ((v0 * v1) * (v0 * (v2 * v0))) :=
  (MoufangLoop.flexible v0 (v1 * (v0 * v2))).symm.trans (s18 q v0 v1 v2)

private theorem s20 (v1 v101 : L) :
    ((v101 * (v1 * v101)) * (v101 * v1)) = ((v101 * v1) * (v101 * (v101 * v1))) :=
  (congrArg (fun slot : L => (slot * (v101 * v1))) (MoufangLoop.flexible v101 v1)).symm.trans
      (MoufangLoop.flexible (v101 * v1) v101)

private theorem s21 (v0 v1 : L) :
    (v0 * (v1 * (v0 * (v0 * v1)))) = ((v0 * v1) * (v0 * (v0 * v1))) :=
  (s3 q v0 v1 (v0 * v1)).symm.trans (s20 q v1 v0)

private theorem s22 (v0 v101 : L) :
    ((v0 * (v0 * v101)) * (loopInv v101)) = (v0 * v0) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (leftAlt q v0 v101)).symm.trans
      (mul_loopInv_cancel_right (v0 * v0) v101)

private theorem s23 (v0 v101 : L) :
    ((v0 * (v0 * (loopInv v101))) * v101) = (v0 * v0) :=
  (congrArg (fun slot : L => (slot * v101)) (leftAlt q v0 (loopInv v101))).symm.trans
      (loopInv_mul_cancel_right (v0 * v0) v101)

private theorem s24 (v0 v1 : L) :
    (v0 * (loopInv v1)) = ((v0 * v1) * ((loopInv v1) * (loopInv v1))) :=
  (congrArg (fun slot : L => (slot * (loopInv v1))) (mul_loopInv_cancel_right v0 v1)).symm.trans
      (rightAlt q (v0 * v1) (loopInv v1))

private theorem s25 (v0 v101 v102 : L) :
    (((v0 * (v101 * v101)) * v102) * v101) = ((v0 * v101) * (v101 * (v102 * v101))) :=
  (congrArg (fun slot : L => ((slot * v102) * v101)) (rightAlt q v0 v101)).symm.trans
      (MoufangLoop.moufang_right v101 v102 (v0 * v101))

private theorem s26 (v100 v102 : L) :
    ((v100 * (v102 * v102)) * v102) = (v100 * (v102 * (v102 * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) (rightAlt q v100 v102)).symm.trans
      (MoufangLoop.moufang_right v102 v102 v100)

private theorem s27 (v100 v101 : L) :
    ((v100 * v101) * (v101 * v101)) = (v100 * (v101 * (v101 * v101))) :=
  (rightAlt q (v100 * v101) v101).symm.trans (MoufangLoop.moufang_right v101 v101 v100)

private theorem s28 (v0 v2 v101 : L) :
    ((v0 * (v101 * (v2 * v101))) * v101) = (((v0 * v101) * v2) * (v101 * v101)) :=
  (congrArg (fun slot : L => (slot * v101)) (MoufangLoop.moufang_right v101 v2 v0)).symm.trans
      (rightAlt q ((v0 * v101) * v2) v101)

private theorem s29 (v1 v101 : L) :
    ((v101 * (v1 * v101)) * v101) = ((v101 * v1) * (v101 * v101)) :=
  (congrArg (fun slot : L => (slot * v101)) (MoufangLoop.flexible v101 v1)).symm.trans (rightAlt
      q (v101 * v1) v101)

private theorem s30 (v0 v1 : L) :
    (v0 * ((v1 * v0) * v0)) = ((v0 * v1) * (v0 * v0)) :=
  (MoufangLoop.flexible v0 (v1 * v0)).symm.trans (s29 q v1 v0)

private theorem s31 (v0 v1 : L) :
    (v0 * (v1 * (v0 * v0))) = ((v0 * v1) * (v0 * v0)) :=
  (congrArg (fun slot : L => (v0 * slot)) (rightAlt q v1 v0)).symm.trans (s30 q v0 v1)

private theorem s32 (v0 v101 : L) :
    ((v0 * (v0 * v101)) * v101) = ((v0 * v0) * (v101 * v101)) :=
  (congrArg (fun slot : L => (slot * v101)) (leftAlt q v0 v101)).symm.trans (rightAlt q (v0 * v0)
      v101)

private theorem s33 (v0 v1 : L) :
    ((v0 * (v0 * v1)) * v1) = (v0 * (v0 * (v1 * v1))) :=
  (s32 q v0 v1).trans (leftAlt q v0 (v1 * v1))

private theorem s34 (v101 : L) :
    ((loopInv q.c) * (v101 * q.c)) = v101 :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (q.comm v101)).symm.trans
      (loopInv_mul_cancel_left q.c v101)

private theorem s35 (v100 : L) :
    ((loopInv v100) * (q.c * v100)) = q.c :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (q.comm v100).symm).symm.trans
      (loopInv_mul_cancel_left v100 q.c)

private theorem s36 (v100 : L) :
    (v100 * (q.c * (loopInv v100))) = q.c :=
  (congrArg (fun slot : L => (v100 * slot)) (q.comm (loopInv v100)).symm).symm.trans
      (mul_loopInv_cancel_left v100 q.c)

private theorem s37 (v101 : L) :
    ((v101 * q.c) * (loopInv v101)) = q.c :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (q.comm v101)).symm.trans
      (mul_loopInv_cancel_right q.c v101)

private theorem s38 (v100 : L) :
    ((q.c * v100) * (loopInv q.c)) = v100 :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) (q.comm v100).symm).symm.trans
      (mul_loopInv_cancel_right v100 q.c)

private theorem s39 (v100 : L) :
    (q.c * (v100 * (loopInv q.c))) = v100 :=
  (q.comm (v100 * (loopInv q.c))).symm.symm.trans (loopInv_mul_cancel_right v100 q.c)

private theorem s40 (v100 v101 : L) :
    (((v100 * v101) * q.c) * v101) = (v100 * (v101 * (v101 * q.c))) :=
  (MoufangLoop.moufang_right v101 q.c v100).trans (congrArg (fun slot : L => (v100 * (v101 *
      slot))) (q.comm v101))

private theorem s41 (v0 v1 : L) :
    ((q.c * (v0 * v1)) * v1) = (v0 * (v1 * (v1 * q.c))) :=
  (congrArg (fun slot : L => (slot * v1)) (q.comm (v0 * v1)).symm).symm.trans (s40 q v0 v1)

private theorem s42 (v100 v102 : L) :
    (((q.c * v100) * v102) * q.c) = (v100 * (q.c * (v102 * q.c))) :=
  (congrArg (fun slot : L => ((slot * v102) * q.c)) (q.comm v100).symm).symm.trans
      (MoufangLoop.moufang_right q.c v102 v100)

private theorem s43 (v0 v1 : L) :
    (q.c * ((q.c * v0) * v1)) = (v0 * (q.c * (v1 * q.c))) :=
  (q.comm ((q.c * v0) * v1)).symm.symm.trans (s42 q v0 v1)

private theorem s44 (v100 v102 : L) :
    (((v100 * q.c) * v102) * q.c) = (v100 * (q.c * (q.c * v102))) :=
  (MoufangLoop.moufang_right q.c v102 v100).trans (congrArg (fun slot : L => (v100 * (q.c *
      slot))) (q.comm v102).symm)

private theorem s45 (v0 v1 : L) :
    (q.c * ((v0 * q.c) * v1)) = (v0 * (q.c * (q.c * v1))) :=
  (q.comm ((v0 * q.c) * v1)).symm.symm.trans (s44 q v0 v1)

private theorem s46 (v100 : L) :
    ((q.c * v100) * v100) = (v100 * (q.c * v100)) :=
  (congrArg (fun slot : L => (slot * v100)) (q.comm v100).symm).symm.trans (MoufangLoop.flexible
      v100 q.c)

private theorem s47 (v0 : L) :
    (q.c * (v0 * v0)) = (v0 * (q.c * v0)) :=
  (rightAlt q q.c v0).symm.trans (s46 q v0)

private theorem s48 (v100 : L) :
    ((v100 * q.c) * q.c) = (v100 * (q.c * q.c)) :=
  (rightAlt q v100 q.c).trans (congrArg (fun slot : L => (v100 * slot)) (q.comm q.c))

private theorem s49 (v0 : L) :
    (q.c * (v0 * q.c)) = (v0 * (q.c * q.c)) :=
  (q.comm (v0 * q.c)).symm.symm.trans (s48 q v0)

private theorem s50 (v1 v100 : L) :
    ((q.c * v100) * v1) = (q.c * (q.c * (v100 * ((loopInv q.c) * v1)))) :=
  (congrArg (fun slot : L => ((q.c * v100) * slot)) (mul_loopInv_cancel_left q.c v1)).symm.trans
      ((s1 q v100 ((loopInv q.c) * v1)).symm)

private theorem s51 (v1 v101 : L) :
    ((q.c * (q.c * (v101 * v1))) * v101) = (q.c * (v101 * ((q.c * v1) * v101))) :=
  (congrArg (fun slot : L => (slot * v101)) ((s1 q v101 v1).symm)).symm.trans
      (MoufangLoop.moufang_right v101 (q.c * v1) q.c)

private theorem s52 (v0 v1 : L) :
    ((v0 * q.c) * (q.c * v1)) = (q.c * (q.c * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * (q.c * v1))) (q.comm v0)).symm.trans ((s1 q v0 v1).symm)

private theorem s53 (v0 v1 : L) :
    ((q.c * v0) * (v1 * q.c)) = (q.c * (q.c * (v0 * v1))) :=
  (congrArg (fun slot : L => ((q.c * v0) * slot)) (q.comm v1)).symm.trans ((s1 q v0 v1).symm)

private theorem s54 (v0 v1 : L) :
    (((loopInv v0) * q.c) * v1) = ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1)))) :=
  (congrArg (fun slot : L => (((loopInv v0) * q.c) * slot)) (loopInv_mul_cancel_left v0
      v1)).symm.trans ((s2 q (loopInv v0) (v0 * v1)).symm)

private theorem s55 (v0 v1 : L) :
    ((q.c * (loopInv v0)) * v1) = ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1)))) :=
  (congrArg (fun slot : L => (slot * v1)) (q.comm (loopInv v0)).symm).symm.trans (s54 q v0 v1)

private theorem s56 (v1 v100 : L) :
    ((v100 * q.c) * v1) = (v100 * (v100 * (q.c * ((loopInv v100) * v1)))) :=
  (congrArg (fun slot : L => ((v100 * q.c) * slot)) (mul_loopInv_cancel_left v100 v1)).symm.trans
      ((s2 q v100 ((loopInv v100) * v1)).symm)

private theorem s57 (v0 v1 : L) :
    ((v0 * (v0 * (q.c * v1))) * (loopInv (v0 * v1))) = (v0 * q.c) :=
  (congrArg (fun slot : L => (slot * (loopInv (v0 * v1)))) ((s2 q v0 v1).symm)).symm.trans
      (mul_loopInv_cancel_right (v0 * q.c) (v0 * v1))

private theorem s58 (v0 v1 : L) :
    ((v0 * (v0 * (q.c * v1))) * ((loopInv v1) * (loopInv v0))) = (v0 * q.c) :=
  (congrArg (fun slot : L => ((v0 * (v0 * (q.c * v1))) * slot)) (loopInv_mul_rev v0
      v1)).symm.trans (s57 q v0 v1)

private theorem s59 (v0 v1 : L) :
    (((v0 * v1) * q.c) * v0) = ((v0 * v1) * ((v0 * v1) * (q.c * (loopInv v1)))) :=
  (congrArg (fun slot : L => (((v0 * v1) * q.c) * slot)) (mul_loopInv_cancel_right v0
      v1)).symm.trans ((s2 q (v0 * v1) (loopInv v1)).symm)

private theorem s60 (v0 v1 : L) :
    ((q.c * (v0 * v1)) * v0) = ((v0 * v1) * ((v0 * v1) * (q.c * (loopInv v1)))) :=
  (congrArg (fun slot : L => (slot * v0)) (q.comm (v0 * v1)).symm).symm.trans (s59 q v0 v1)

private theorem s61 (v1 v100 : L) :
    ((v100 * (v100 * (q.c * v1))) * q.c) = (v100 * (q.c * ((v100 * v1) * q.c))) :=
  (congrArg (fun slot : L => (slot * q.c)) ((s2 q v100 v1).symm)).symm.trans
      (MoufangLoop.moufang_right q.c (v100 * v1) v100)

private theorem s62 (v0 v1 : L) :
    (q.c * (v0 * (v0 * (q.c * v1)))) = (v0 * (q.c * ((v0 * v1) * q.c))) :=
  (q.comm (v0 * (v0 * (q.c * v1)))).symm.symm.trans (s61 q v1 v0)

private theorem s63 (v0 v1 : L) :
    (q.c * (v0 * (v0 * (q.c * v1)))) = (v0 * (q.c * (q.c * (v0 * v1)))) :=
  (s62 q v0 v1).trans (congrArg (fun slot : L => (v0 * (q.c * slot))) (q.comm (v0 * v1)).symm)

private theorem s64 (v1 v101 : L) :
    (((v101 * v1) * q.c) * (v101 * (v1 * v101))) = ((v101 * v1) * ((v101 * v1) * (q.c * v101))) :=
  (congrArg (fun slot : L => (((v101 * v1) * q.c) * slot)) (MoufangLoop.flexible v101
      v1)).symm.trans ((s2 q (v101 * v1) v101).symm)

private theorem s65 (v0 v1 : L) :
    ((q.c * (v0 * v1)) * (v0 * (v1 * v0))) = ((v0 * v1) * ((v0 * v1) * (q.c * v0))) :=
  (congrArg (fun slot : L => (slot * (v0 * (v1 * v0)))) (q.comm (v0 * v1)).symm).symm.trans (s64
      q v1 v0)

private theorem s66 :
    (((q.c * q.a) * q.b) * (loopInv q.d)) = (q.c * (q.a * q.b)) :=
  (congrArg (fun slot : L => (slot * (loopInv q.d))) (q.assoc)).symm.trans
      (mul_loopInv_cancel_right (q.c * (q.a * q.b)) q.d)

private theorem s67 (v0 v1 v102 : L) :
    (((v0 * v1) * v1) * v102) = ((v0 * v1) * ((loopInv v0) * ((v0 * v1) * v102))) :=
  (congrArg (fun slot : L => (((v0 * v1) * slot) * v102)) (loopInv_mul_cancel_left v0
      v1)).symm.trans (s3 q (v0 * v1) (loopInv v0) v102)

private theorem s68 (v0 v1 v2 : L) :
    ((v0 * (v1 * v1)) * v2) = ((v0 * v1) * ((loopInv v0) * ((v0 * v1) * v2))) :=
  (congrArg (fun slot : L => (slot * v2)) (rightAlt q v0 v1)).symm.trans (s67 q v0 v1 v2)

private theorem s69 (v1 v101 v102 : L) :
    ((((loopInv v101) * v1) * v1) * v102) = (((loopInv v101) * v1) * (v101 * (((loopInv v101) *
      v1) * v102))) :=
  (congrArg (fun slot : L => ((((loopInv v101) * v1) * slot) * v102)) (mul_loopInv_cancel_left
      v101 v1)).symm.trans (s3 q ((loopInv v101) * v1) v101 v102)

private theorem s70 (v0 v1 v2 : L) :
    (((loopInv v0) * (v1 * v1)) * v2) = (((loopInv v0) * v1) * (v0 * (((loopInv v0) * v1) * v2))) :=
  (congrArg (fun slot : L => (slot * v2)) (rightAlt q (loopInv v0) v1)).symm.trans (s69 q v1 v0 v2)

private theorem s71 (v0 v1 v101 : L) :
    ((v0 * (v1 * (v0 * v101))) * (loopInv v101)) = (v0 * (v1 * v0)) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (s3 q v0 v1 v101)).symm.trans
      (mul_loopInv_cancel_right (v0 * (v1 * v0)) v101)

private theorem s72 (v0 v1 v102 : L) :
    (((loopInv v1) * v0) * v102) = ((loopInv v1) * ((v0 * v1) * ((loopInv v1) * v102))) :=
  (congrArg (fun slot : L => (((loopInv v1) * slot) * v102)) (mul_loopInv_cancel_right v0
      v1)).symm.trans (s3 q (loopInv v1) (v0 * v1) v102)

private theorem s73 (v0 v1 v101 : L) :
    ((v0 * (v1 * (v0 * (loopInv v101)))) * v101) = (v0 * (v1 * v0)) :=
  (congrArg (fun slot : L => (slot * v101)) (s3 q v0 v1 (loopInv v101))).symm.trans
      (loopInv_mul_cancel_right (v0 * (v1 * v0)) v101)

private theorem s74 (v0 v100 v102 : L) :
    ((v100 * v0) * v102) = (v100 * ((v0 * (loopInv v100)) * (v100 * v102))) :=
  (congrArg (fun slot : L => ((v100 * slot) * v102)) (loopInv_mul_cancel_right v0
      v100)).symm.trans (s3 q v100 (v0 * (loopInv v100)) v102)

private theorem s75 (v0 v1 v101 v102 : L) :
    (((v0 * (v1 * (v0 * v101))) * v102) * v101) = ((v0 * (v1 * v0)) * (v101 * (v102 * v101))) :=
  (congrArg (fun slot : L => ((slot * v102) * v101)) (s3 q v0 v1 v101)).symm.trans
      (MoufangLoop.moufang_right v101 v102 (v0 * (v1 * v0)))

private theorem s76 (v0 v1 v2 v3 : L) :
    (((v0 * (v1 * (v0 * v2))) * v3) * v2) = (v0 * (v1 * (v0 * (v2 * (v3 * v2))))) :=
  (s75 q v0 v1 v2 v3).trans (s3 q v0 v1 (v2 * (v3 * v2)))

private theorem s77 (v0 v100 v102 : L) :
    ((v100 * (v0 * (v0 * v100))) * v102) = (v100 * ((v0 * v0) * (v100 * v102))) :=
  (congrArg (fun slot : L => ((v100 * slot) * v102)) (leftAlt q v0 v100)).symm.trans (s3 q v100
      (v0 * v0) v102)

private theorem s78 (v0 v1 v2 : L) :
    ((v0 * (v1 * (v1 * v0))) * v2) = (v0 * (v1 * (v1 * (v0 * v2)))) :=
  (s77 q v1 v0 v2).trans (congrArg (fun slot : L => (v0 * slot)) (leftAlt q v1 (v0 * v2)))

private theorem s79 (v0 v1 : L) :
    (q.c * (v0 * (v1 * v0))) = (v0 * (v1 * (v0 * q.c))) :=
  (q.comm (v0 * (v1 * v0))).trans (s3 q v0 v1 q.c)

private theorem s80 (v101 v102 : L) :
    ((q.c * (q.c * v101)) * v102) = (q.c * (v101 * (q.c * v102))) :=
  (congrArg (fun slot : L => ((q.c * slot) * v102)) (q.comm v101).symm).symm.trans (s3 q q.c v101
      v102)

private theorem s81 (v100 v101 : L) :
    ((v100 * (v101 * v100)) * q.c) = (v100 * (v101 * (q.c * v100))) :=
  (s3 q v100 v101 q.c).trans (congrArg (fun slot : L => (v100 * (v101 * slot))) (q.comm v100).symm)

private theorem s82 (v0 v1 : L) :
    (q.c * (v0 * (v1 * v0))) = (v0 * (v1 * (q.c * v0))) :=
  (q.comm (v0 * (v1 * v0))).symm.symm.trans (s81 q v0 v1)

private theorem s83 (v102 : L) :
    ((q.d * ((q.c * q.a) * q.b)) * v102) = (q.d * ((q.c * (q.a * q.b)) * (q.d * v102))) :=
  (congrArg (fun slot : L => ((q.d * slot) * v102)) (q.assoc)).symm.trans (s3 q q.d (q.c * (q.a *
      q.b)) v102)

private theorem s84 (v0 v1 v100 v102 : L) :
    ((v100 * (v0 * (v1 * (v0 * v100)))) * v102) = (v100 * ((v0 * (v1 * v0)) * (v100 * v102))) :=
  (congrArg (fun slot : L => ((v100 * slot) * v102)) (s3 q v0 v1 v100)).symm.trans (s3 q v100 (v0
      * (v1 * v0)) v102)

private theorem s85 (v0 v1 v2 v3 : L) :
    ((v0 * (v1 * (v2 * (v1 * v0)))) * v3) = (v0 * (v1 * (v2 * (v1 * (v0 * v3))))) :=
  (s84 q v1 v2 v0 v3).trans (congrArg (fun slot : L => (v0 * slot)) (s3 q v1 v2 (v0 * v3)))

private theorem s86 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * v0))) = (q.c * (v0 * ((q.c * v1) * v0))) :=
  (s80 q (v0 * v1) v0).symm.trans (s51 q v1 v0)

private theorem s87 (v1 v2 v100 : L) :
    ((loopInv v100) * ((v100 * v1) * (v2 * v100))) = ((v1 * v2) * v100) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) ((s4 q v100 v1 v2).symm).symm).symm.trans
      (loopInv_mul_cancel_left v100 ((v1 * v2) * v100))

private theorem s88 (v0 v1 v101 : L) :
    (((v0 * v1) * v101) * v1) = ((v0 * v1) * ((v101 * (loopInv v0)) * (v0 * v1))) :=
  (congrArg (fun slot : L => (((v0 * v1) * v101) * slot)) (loopInv_mul_cancel_left v0
      v1)).symm.trans ((s4 q (v0 * v1) v101 (loopInv v0)).symm)

private theorem s89 (v0 v1 v2 : L) :
    (v0 * (v1 * (v2 * v1))) = ((v0 * v1) * ((v2 * (loopInv v0)) * (v0 * v1))) :=
  (MoufangLoop.moufang_right v1 v2 v0).symm.trans (s88 q v0 v1 v2)

private theorem s90 (v0 v1 v100 : L) :
    ((v100 * (loopInv v0)) * ((v0 * v1) * v100)) = (v100 * (v1 * v100)) :=
  ((s4 q v100 (loopInv v0) (v0 * v1)).symm).trans (congrArg (fun slot : L => (v100 * (slot *
      v100))) (loopInv_mul_cancel_left v0 v1))

private theorem s91 (v1 v2 v100 : L) :
    (v100 * (((loopInv v100) * v1) * (v2 * (loopInv v100)))) = ((v1 * v2) * (loopInv v100)) :=
  (congrArg (fun slot : L => (v100 * slot)) ((s4 q (loopInv v100) v1 v2).symm).symm).symm.trans
      (mul_loopInv_cancel_left v100 ((v1 * v2) * (loopInv v100)))

private theorem s92 (v0 v1 v102 : L) :
    (v0 * (v102 * (v0 * v1))) = ((v0 * v1) * (((loopInv v1) * v102) * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * (v102 * (v0 * v1)))) (mul_loopInv_cancel_right v0
      v1)).symm.trans ((s4 q (v0 * v1) (loopInv v1) v102).symm)

private theorem s93 (v0 v1 v101 : L) :
    (((loopInv v1) * v101) * v0) = ((loopInv v1) * ((v101 * (v0 * v1)) * (loopInv v1))) :=
  (congrArg (fun slot : L => (((loopInv v1) * v101) * slot)) (mul_loopInv_cancel_right v0
      v1)).symm.trans ((s4 q (loopInv v1) v101 (v0 * v1)).symm)

private theorem s94 (v0 v101 v102 : L) :
    (v0 * (v102 * (v0 * (loopInv v101)))) = ((v0 * (loopInv v101)) * ((v101 * v102) * (v0 *
      (loopInv v101)))) :=
  (congrArg (fun slot : L => (slot * (v102 * (v0 * (loopInv v101))))) (loopInv_mul_cancel_right
      v0 v101)).symm.trans ((s4 q (v0 * (loopInv v101)) v101 v102).symm)

private theorem s95 (v0 v100 v102 : L) :
    ((v100 * (v0 * (loopInv v102))) * (v102 * v100)) = (v100 * (v0 * v100)) :=
  ((s4 q v100 (v0 * (loopInv v102)) v102).symm).trans (congrArg (fun slot : L => (v100 * (slot *
      v100))) (loopInv_mul_cancel_right v0 v102))

private theorem s96 (v0 v1 v2 : L) :
    ((v0 * ((v1 * v2) * v0)) * (v0 * v1)) = ((v0 * v1) * ((v2 * v0) * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * (v0 * v1))) ((s4 q v0 v1 v2).symm)).symm.trans
      (MoufangLoop.flexible (v0 * v1) (v2 * v0))

private theorem s97 (v0 v1 v2 : L) :
    (v0 * ((v1 * v2) * (v0 * (v0 * v1)))) = ((v0 * v1) * ((v2 * v0) * (v0 * v1))) :=
  (s3 q v0 (v1 * v2) (v0 * v1)).symm.trans (s96 q v0 v1 v2)

private theorem s98 (v100 v102 : L) :
    ((v100 * v102) * (v102 * v100)) = (v100 * (v102 * (v102 * v100))) :=
  ((s4 q v100 v102 v102).symm).trans (congrArg (fun slot : L => (v100 * slot)) (leftAlt q v102
      v100))

private theorem s99 (v0 v101 v102 : L) :
    ((v0 * (v101 * v101)) * (v102 * (v0 * v101))) = ((v0 * v101) * ((v101 * v102) * (v0 * v101))) :=
  (congrArg (fun slot : L => (slot * (v102 * (v0 * v101)))) (rightAlt q v0 v101)).symm.trans ((s4
      q (v0 * v101) v101 v102).symm)

private theorem s100 (v100 v101 : L) :
    ((v100 * v101) * (v100 * q.c)) = (v100 * ((v101 * q.c) * v100)) :=
  (congrArg (fun slot : L => ((v100 * v101) * slot)) (q.comm v100)).symm.trans ((s4 q v100 v101
      q.c).symm)

private theorem s101 (v100 v101 : L) :
    ((v100 * v101) * (q.c * v100)) = (v100 * ((q.c * v101) * v100)) :=
  ((s4 q v100 v101 q.c).symm).trans (congrArg (fun slot : L => (v100 * (slot * v100))) (q.comm
      v101).symm)

private theorem s102 (v100 : L) :
    ((v100 * (q.c * (q.a * q.b))) * (q.d * v100)) = (v100 * (((q.c * q.a) * q.b) * v100)) :=
  ((s4 q v100 (q.c * (q.a * q.b)) q.d).symm).trans (congrArg (fun slot : L => (v100 * (slot *
      v100))) (q.assoc))

private theorem s103 (v1 v2 v100 v102 : L) :
    (((v100 * v1) * (v2 * v100)) * v102) = (v100 * ((v1 * v2) * (v100 * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) ((s4 q v100 v1 v2).symm).symm).symm.trans (s3 q v100
      (v1 * v2) v102)

private theorem s104 (v0 v1 : L) :
    (((loopInv v1) * (loopInv v0)) * (v0 * v1)) = (1 : L) :=
  (congrArg (fun slot : L => (slot * (v0 * v1))) (loopInv_mul_rev v0 v1)).symm.trans (s5 q (v0 *
      v1))

private theorem s105 (v0 : L) :
    ((loopInv q.c) * v0) = (v0 * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (loopInv_mul_cancel_right v0
      q.c)).symm.trans (s34 q (v0 * (loopInv q.c)))

private theorem s106 (v100 : L) :
    ((v100 * ((loopInv q.c) * v100)) * q.c) = (v100 * v100) :=
  (s3 q v100 (loopInv q.c) q.c).trans (congrArg (fun slot : L => (v100 * slot)) (s34 q v100))

private theorem s107 (v0 : L) :
    (q.c * (v0 * ((loopInv q.c) * v0))) = (v0 * v0) :=
  (q.comm (v0 * ((loopInv q.c) * v0))).symm.symm.trans (s106 q v0)

private theorem s108 (v0 v2 v100 v102 : L) :
    (((loopInv v100) * (loopInv ((v0 * v100) * v2))) * ((v0 * (v100 * (v2 * v100))) * v102)) =
      v102 :=
  (congrArg (fun slot : L => (((loopInv v100) * (loopInv ((v0 * v100) * v2))) * (slot * v102)))
      (MoufangLoop.moufang_right v100 v2 v0)).symm.trans (s7 q ((v0 * v100) * v2) v100 v102)

private theorem s109 (v0 v1 v2 v3 : L) :
    (((loopInv v0) * ((loopInv v2) * (loopInv (v1 * v0)))) * ((v1 * (v0 * (v2 * v0))) * v3)) = v3 :=
  (congrArg (fun slot : L => (((loopInv v0) * slot) * ((v1 * (v0 * (v2 * v0))) * v3)))
      (loopInv_mul_rev (v1 * v0) v2)).symm.trans (s108 q v1 v2 v0 v3)

private theorem s110 (v0 v1 v2 v3 : L) :
    (((loopInv v0) * ((loopInv v1) * ((loopInv v0) * (loopInv v2)))) * ((v2 * (v0 * (v1 * v0))) *
      v3)) = v3 :=
  (congrArg (fun slot : L => (((loopInv v0) * ((loopInv v1) * slot)) * ((v2 * (v0 * (v1 * v0))) *
      v3))) (loopInv_mul_rev v2 v0)).symm.trans (s109 q v0 v2 v1 v3)

private theorem s111 (v0 v1 v2 : L) :
    ((((v1 * v0) * v2) * (loopInv v0)) * ((loopInv v1) * ((v1 * v0) * v2))) = (((v1 * v0) * v2) *
      v2) :=
  ((s4 q ((v1 * v0) * v2) (loopInv v0) (loopInv v1)).symm).trans (congrArg (fun slot : L => (((v1
      * v0) * v2) * slot)) (s7 q v1 v0 v2))

private theorem s112 (v0 v1 v2 : L) :
    ((((v0 * v1) * v2) * (loopInv v1)) * ((loopInv v0) * ((v0 * v1) * v2))) = ((v0 * v1) * (v2 *
      v2)) :=
  (s111 q v1 v0 v2).trans (rightAlt q (v0 * v1) v2)

private theorem s113 (v100 v102 : L) :
    ((q.c * v102) * (q.c * (loopInv v100))) = (v100 * ((q.c * (loopInv v100)) * (v102 * (q.c *
      (loopInv v100))))) :=
  (congrArg (fun slot : L => ((slot * v102) * (q.c * (loopInv v100)))) (s36 q v100)).symm.trans
      (MoufangLoop.moufang_right (q.c * (loopInv v100)) v102 v100)

private theorem s114 (v0 v1 : L) :
    (q.c * (q.c * (v0 * (loopInv v1)))) = (v1 * ((q.c * (loopInv v1)) * (v0 * (q.c * (loopInv
      v1))))) :=
  ((s1 q v0 (loopInv v1)).symm).symm.trans (s113 q v1 v0)

private theorem s115 (v0 v1 : L) :
    (q.c * (q.c * (v0 * (loopInv v1)))) = (v1 * ((loopInv v1) * ((loopInv v1) * (q.c * (v1 * (v0
      * (q.c * (loopInv v1)))))))) :=
  (s114 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) (s55 q v1 (v0 * (q.c * (loopInv
      v1)))))

private theorem s116 (v0 v1 : L) :
    (q.c * (q.c * (v0 * (loopInv v1)))) = ((loopInv v1) * (q.c * (v1 * (v0 * (q.c * (loopInv
      v1)))))) :=
  (s115 q v0 v1).trans (mul_loopInv_cancel_left v1 ((loopInv v1) * (q.c * (v1 * (v0 * (q.c *
      (loopInv v1)))))))

private theorem s117 (v101 v102 : L) :
    (((q.c * (loopInv v102)) * v101) * q.c) = ((q.c * (loopInv v102)) * ((v101 * v102) * (q.c *
      (loopInv v102)))) :=
  (congrArg (fun slot : L => (((q.c * (loopInv v102)) * v101) * slot)) (s36 q v102)).symm.trans
      ((s4 q (q.c * (loopInv v102)) v101 v102).symm)

private theorem s118 (v0 v1 : L) :
    (((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1)))) * q.c) = ((q.c * (loopInv v0)) * ((v1 *
      v0) * (q.c * (loopInv v0)))) :=
  (congrArg (fun slot : L => (slot * q.c)) (s55 q v0 v1)).symm.trans (s117 q v1 v0)

private theorem s119 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1))))) = ((q.c * (loopInv v0)) * ((v1 *
      v0) * (q.c * (loopInv v0)))) :=
  (q.comm ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1))))).symm.symm.trans (s118 q v0 v1)

private theorem s120 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1))))) = ((loopInv v0) * ((loopInv v0) *
      (q.c * (v0 * ((v1 * v0) * (q.c * (loopInv v0))))))) :=
  (s119 q v0 v1).trans (s55 q v0 ((v1 * v0) * (q.c * (loopInv v0))))

private theorem s121 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1))))) = ((loopInv v0) * (q.c * (q.c *
      ((v1 * v0) * (loopInv v0))))) :=
  (s120 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v0) * slot)) ((s116 q (v1 * v0)
      v0).symm))

private theorem s122 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1))))) = ((loopInv v0) * (q.c * (q.c *
      v1))) :=
  (s121 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v0) * (q.c * (q.c * slot))))
      (mul_loopInv_cancel_right v1 v0))

private theorem s123 (v0 v102 : L) :
    (((loopInv v0) * q.c) * v102) = ((loopInv v0) * ((v0 * q.c) * ((loopInv v0) * v102))) :=
  (congrArg (fun slot : L => (((loopInv v0) * slot) * v102)) (s37 q v0)).symm.trans (s3 q
      (loopInv v0) (v0 * q.c) v102)

private theorem s124 (v0 v1 : L) :
    ((q.c * (loopInv v0)) * v1) = ((loopInv v0) * ((v0 * q.c) * ((loopInv v0) * v1))) :=
  (congrArg (fun slot : L => (slot * v1)) (q.comm (loopInv v0)).symm).symm.trans (s123 q v0 v1)

private theorem s125 (v0 v1 : L) :
    ((loopInv v0) * ((loopInv v0) * (q.c * (v0 * v1)))) = ((loopInv v0) * ((v0 * q.c) * ((loopInv
      v0) * v1))) :=
  (s55 q v0 v1).symm.trans (s124 q v0 v1)

private theorem s126 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((v0 * q.c) * ((loopInv v0) * v1)))) = ((loopInv v0) * (q.c * (q.c *
      v1))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s125 q v0 v1)).symm.trans (s122 q v0 v1)

private theorem s127 (v0 v102 : L) :
    ((v0 * v102) * (loopInv q.c)) = ((q.c * v0) * ((loopInv q.c) * (v102 * (loopInv q.c)))) :=
  (congrArg (fun slot : L => ((slot * v102) * (loopInv q.c))) (s38 q v0)).symm.trans
      (MoufangLoop.moufang_right (loopInv q.c) v102 (q.c * v0))

private theorem s128 (v0 v102 : L) :
    (((loopInv q.c) * v0) * v102) = ((loopInv q.c) * ((q.c * v0) * ((loopInv q.c) * v102))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * slot) * v102)) (s38 q v0)).symm.trans (s3 q
      (loopInv q.c) (q.c * v0) v102)

private theorem s129 (v0 v100 : L) :
    ((v100 * (q.c * v0)) * ((loopInv q.c) * v100)) = (v100 * (v0 * v100)) :=
  ((s4 q v100 (q.c * v0) (loopInv q.c)).symm).trans (congrArg (fun slot : L => (v100 * (slot *
      v100))) (s38 q v0))

private theorem s130 (v0 : L) :
    (q.c * (v0 * ((loopInv q.c) * (loopInv q.c)))) = (v0 * (loopInv q.c)) :=
  (congrArg (fun slot : L => (q.c * slot)) (rightAlt q v0 (loopInv q.c))).symm.trans (s39 q (v0 *
      (loopInv q.c)))

private theorem s131 (v0 v101 : L) :
    (v0 * (q.c * v101)) = (q.c * (q.c * ((v0 * (loopInv q.c)) * v101))) :=
  (congrArg (fun slot : L => (slot * (q.c * v101))) (s39 q v0)).symm.trans ((s1 q (v0 * (loopInv
      q.c)) v101).symm)

private theorem s132 (v0 v102 : L) :
    (v0 * (v102 * q.c)) = (q.c * (((v0 * (loopInv q.c)) * v102) * q.c)) :=
  (congrArg (fun slot : L => (slot * (v102 * q.c))) (s39 q v0)).symm.trans ((s4 q q.c (v0 *
      (loopInv q.c)) v102).symm)

private theorem s133 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = (q.c * (q.c * ((v0 * (loopInv q.c)) * v1))) :=
  (s132 q v0 v1).trans (congrArg (fun slot : L => (q.c * slot)) (q.comm ((v0 * (loopInv q.c)) *
      v1)).symm)

private theorem s134 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = (v0 * (q.c * v1)) :=
  (s133 q v0 v1).trans ((s131 q v0 v1).symm)

private theorem s135 (v100 : L) :
    (((loopInv q.c) * v100) * v100) = (v100 * ((loopInv q.c) * v100)) :=
  (congrArg (fun slot : L => (slot * v100)) (s105 q v100).symm).symm.trans (MoufangLoop.flexible
      v100 (loopInv q.c))

private theorem s136 (v0 : L) :
    ((loopInv q.c) * (v0 * v0)) = (v0 * ((loopInv q.c) * v0)) :=
  (rightAlt q (loopInv q.c) v0).symm.trans (s135 q v0)

private theorem s137 (v0 v100 v102 : L) :
    ((v100 * ((loopInv v0) * v102)) * ((loopInv v102) * v0)) = v100 :=
  (congrArg (fun slot : L => ((v100 * ((loopInv v0) * v102)) * ((loopInv v102) * slot)))
      (loopInv_loopInv v0)).symm.trans (s8 q (loopInv v0) v102 v100)

private theorem s138 (v0 v2 v101 v102 : L) :
    ((v0 * ((v101 * v102) * (v2 * (v101 * v102)))) * ((loopInv v102) * (loopInv v101))) = ((v0 *
      (v101 * v102)) * v2) :=
  (congrArg (fun slot : L => (slot * ((loopInv v102) * (loopInv v101))))
      (MoufangLoop.moufang_right (v101 * v102) v2 v0)).symm.trans (s8 q v101 v102 ((v0 * (v101 *
      v102)) * v2))

private theorem s139 (v100 v102 : L) :
    ((v100 * (v102 * q.c)) * ((loopInv v102) * (loopInv q.c))) = v100 :=
  (congrArg (fun slot : L => ((v100 * slot) * ((loopInv v102) * (loopInv q.c)))) (q.comm
      v102)).symm.trans (s8 q q.c v102 v100)

private theorem s140 (v0 v100 : L) :
    ((q.c * v100) * (v0 * (q.c * v0))) = (q.c * (q.c * (v100 * (v0 * v0)))) :=
  (congrArg (fun slot : L => ((q.c * v100) * slot)) (s47 q v0)).symm.trans ((s1 q v100 (v0 *
      v0)).symm)

private theorem s141 (v100 v102 : L) :
    ((q.c * (v100 * v100)) * v102) = (v100 * (q.c * (v100 * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) (s47 q v100).symm).symm.trans (s3 q v100 q.c v102)

private theorem s142 (v100 v102 : L) :
    ((v100 * ((loopInv q.c) * (loopInv v102))) * (q.c * v102)) = v100 :=
  (congrArg (fun slot : L => ((v100 * ((loopInv q.c) * (loopInv v102))) * slot)) (q.comm
      v102).symm).symm.trans (s9 q v102 q.c v100)

private theorem s143 (v100 v101 : L) :
    ((q.c * ((v100 * v101) * q.c)) * v101) = (v100 * (v101 * ((q.c * q.c) * v101))) :=
  (congrArg (fun slot : L => (slot * v101)) (s49 q (v100 * v101)).symm).symm.trans
      (MoufangLoop.moufang_right v101 (q.c * q.c) v100)

private theorem s144 (v0 v1 : L) :
    ((q.c * (q.c * (v0 * v1))) * v1) = (v0 * (v1 * ((q.c * q.c) * v1))) :=
  (congrArg (fun slot : L => ((q.c * slot) * v1)) (q.comm (v0 * v1)).symm).symm.trans (s143 q v0 v1)

private theorem s145 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * v1))) = (v0 * (v1 * ((q.c * q.c) * v1))) :=
  (s80 q (v0 * v1) v1).symm.trans (s144 q v0 v1)

private theorem s146 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * v1))) = (v0 * (v1 * (q.c * (q.c * v1)))) :=
  (s145 q v0 v1).trans (congrArg (fun slot : L => (v0 * (v1 * slot))) (leftAlt q q.c v1))

private theorem s147 (v0 v1 v100 : L) :
    (((loopInv v100) * ((loopInv v1) * (loopInv v0))) * ((v0 * v1) * v100)) = (1 : L) :=
  (congrArg (fun slot : L => (((loopInv v100) * slot) * ((v0 * v1) * v100))) (loopInv_mul_rev v0
      v1)).symm.trans (s104 q (v0 * v1) v100)

private theorem s148 (v1 v2 : L) :
    ((v1 * v2) * (q.c * v1)) = (((q.c * v1) * (v2 * (q.c * v1))) * (loopInv q.c)) :=
  ((s10 q q.c v1 v2).symm).symm.trans (s105 q ((q.c * v1) * (v2 * (q.c * v1))))

private theorem s149 (v0 v1 : L) :
    ((v0 * v1) * (q.c * v0)) = ((q.c * v0) * (v1 * ((q.c * v0) * (loopInv q.c)))) :=
  (s148 q v0 v1).trans (s3 q (q.c * v0) v1 (loopInv q.c))

private theorem s150 (v0 v1 : L) :
    ((v0 * v1) * (q.c * v0)) = ((q.c * v0) * (v1 * v0)) :=
  (s149 q v0 v1).trans (congrArg (fun slot : L => ((q.c * v0) * (v1 * slot))) (s38 q v0))

private theorem s151 (v1 v100 : L) :
    ((loopInv v100) * (v1 * v100)) = (((loopInv v100) * v1) * v100) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) ((s14 q v1 v100).symm)).symm.trans
      (loopInv_mul_cancel_left v100 (((loopInv v100) * v1) * v100))

private theorem s152 (v0 v1 : L) :
    ((v0 * v1) * (((loopInv (v0 * v1)) * (loopInv v0)) * (v0 * v1))) = v1 :=
  ((s14 q (loopInv v0) (v0 * v1)).symm).trans (loopInv_mul_cancel_left v0 v1)

private theorem s153 (v0 v1 : L) :
    ((v0 * v1) * ((((loopInv v1) * (loopInv v0)) * (loopInv v0)) * (v0 * v1))) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * ((slot * (loopInv v0)) * (v0 * v1)))) (loopInv_mul_rev
      v0 v1)).symm.trans (s152 q v0 v1)

private theorem s154 (v0 v1 : L) :
    ((v0 * v1) * (((loopInv v1) * ((loopInv v0) * (loopInv v0))) * (v0 * v1))) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * (slot * (v0 * v1)))) (rightAlt q (loopInv v1) (loopInv
      v0))).symm.trans (s153 q v0 v1)

private theorem s155 (v0 v1 : L) :
    ((v0 * v1) * (((loopInv v1) * (loopInv v0)) * (v1 * (((loopInv v1) * (loopInv v0)) * (v0 *
      v1))))) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * slot)) (s70 q v1 (loopInv v0) (v0 * v1))).symm.trans
      (s154 q v0 v1)

private theorem s156 (v0 v1 : L) :
    ((v0 * v1) * (((loopInv v1) * (loopInv v0)) * (v1 * (1 : L)))) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * (((loopInv v1) * (loopInv v0)) * (v1 * slot)))) (s104 q
      v0 v1)).symm.trans (s155 q v0 v1)

private theorem s157 (v0 v1 : L) :
    ((v0 * v1) * (((loopInv v1) * (loopInv v0)) * v1)) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * (((loopInv v1) * (loopInv v0)) * slot))) (Loop.mul_one
      v1)).symm.trans (s156 q v0 v1)

private theorem s158 (v0 v1 : L) :
    ((v0 * v1) * ((loopInv v1) * ((loopInv v0) * v1))) = v1 :=
  (congrArg (fun slot : L => ((v0 * v1) * slot)) ((s151 q (loopInv v0) v1).symm)).symm.trans
      (s157 q v0 v1)

private theorem s159 (v1 v100 : L) :
    (v100 * (v1 * (loopInv v100))) = (((loopInv (loopInv v100)) * v1) * (loopInv v100)) :=
  (congrArg (fun slot : L => (v100 * slot)) ((s14 q v1 (loopInv v100)).symm)).symm.trans
      (mul_loopInv_cancel_left v100 (((loopInv (loopInv v100)) * v1) * (loopInv v100)))

private theorem s160 (v0 v1 : L) :
    (v0 * (v1 * (loopInv v0))) = ((v0 * v1) * (loopInv v0)) :=
  (s159 q v1 v0).trans (congrArg (fun slot : L => ((slot * v1) * (loopInv v0))) (loopInv_loopInv
      v0))

private theorem s161 (v1 v100 v102 : L) :
    ((v1 * v100) * v102) = (v100 * (((loopInv v100) * v1) * (v100 * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) ((s14 q v1 v100).symm)).symm.trans (s3 q v100
      ((loopInv v100) * v1) v102)

private theorem s162 (v1 v100 : L) :
    (v100 * (((loopInv v100) * (v1 * q.c)) * v100)) = ((q.c * v1) * v100) :=
  (congrArg (fun slot : L => (v100 * (slot * v100))) ((s134 q (loopInv v100)
      v1).symm)).symm.trans ((s14 q (q.c * v1) v100).symm)

private theorem s163 (v0 v1 : L) :
    (v0 * ((loopInv v0) * ((v1 * q.c) * v0))) = ((q.c * v1) * v0) :=
  (congrArg (fun slot : L => (v0 * slot)) ((s151 q (v1 * q.c) v0).symm)).symm.trans (s162 q v1 v0)

private theorem s164 (v0 v1 : L) :
    ((v1 * q.c) * v0) = ((q.c * v1) * v0) :=
  (mul_loopInv_cancel_left v0 ((v1 * q.c) * v0)).symm.trans (s163 q v0 v1)

private theorem s165 (v0 v1 : L) :
    (((v0 * v1) * v0) * (loopInv (loopInv v1))) = ((v0 * v1) * (v0 * v1)) :=
  (congrArg (fun slot : L => (((v0 * v1) * slot) * (loopInv (loopInv v1))))
      (mul_loopInv_cancel_right v0 v1)).symm.trans (s22 q (v0 * v1) (loopInv v1))

private theorem s166 (v0 v1 : L) :
    ((v0 * (v1 * v0)) * (loopInv (loopInv v1))) = ((v0 * v1) * (v0 * v1)) :=
  (congrArg (fun slot : L => (slot * (loopInv (loopInv v1)))) (MoufangLoop.flexible v0
      v1)).symm.trans (s165 q v0 v1)

private theorem s167 (v0 v1 : L) :
    ((v0 * (v1 * v0)) * v1) = ((v0 * v1) * (v0 * v1)) :=
  (congrArg (fun slot : L => ((v0 * (v1 * v0)) * slot)) (loopInv_loopInv v1)).symm.trans (s166 q
      v0 v1)

private theorem s168 (v0 v1 : L) :
    (v0 * (v1 * (v0 * v1))) = ((v0 * v1) * (v0 * v1)) :=
  (s3 q v0 v1 v1).symm.trans (s167 q v0 v1)

private theorem s169 (v0 v1 : L) :
    ((v0 * v0) * (loopInv v1)) = ((v0 * (v0 * v1)) * ((loopInv v1) * (loopInv v1))) :=
  (congrArg (fun slot : L => (slot * (loopInv v1))) (s22 q v0 v1)).symm.trans (rightAlt q (v0 *
      (v0 * v1)) (loopInv v1))

private theorem s170 (v0 v1 : L) :
    (v0 * (v0 * (loopInv v1))) = ((v0 * (v0 * v1)) * ((loopInv v1) * (loopInv v1))) :=
  (leftAlt q v0 (loopInv v1)).symm.trans (s169 q v0 v1)

private theorem s171 (v0 v100 v102 : L) :
    ((v100 * (v0 * (v0 * (loopInv v102)))) * (v102 * v100)) = (v100 * ((v0 * v0) * v100)) :=
  ((s4 q v100 (v0 * (v0 * (loopInv v102))) v102).symm).trans (congrArg (fun slot : L => (v100 *
      (slot * v100))) (s23 q v0 v102))

private theorem s172 (v0 v1 v2 : L) :
    ((v0 * (v1 * (v1 * (loopInv v2)))) * (v2 * v0)) = (v0 * (v1 * (v1 * v0))) :=
  (s171 q v1 v0 v2).trans (congrArg (fun slot : L => (v0 * slot)) (leftAlt q v1 v0))

private theorem s173 (v0 v1 v100 : L) :
    ((v100 * ((loopInv v1) * v0)) * (loopInv (loopInv v1))) = ((v100 * (loopInv v1)) * (v0 * v1)) :=
  (congrArg (fun slot : L => ((v100 * ((loopInv v1) * slot)) * (loopInv (loopInv v1))))
      (mul_loopInv_cancel_right v0 v1)).symm.trans (s11 q v100 (v0 * v1) (loopInv v1))

private theorem s174 (v0 v1 v2 : L) :
    ((v0 * ((loopInv v1) * v2)) * v1) = ((v0 * (loopInv v1)) * (v2 * v1)) :=
  (congrArg (fun slot : L => ((v0 * ((loopInv v1) * v2)) * slot)) (loopInv_loopInv
      v1)).symm.trans (s173 q v2 v1 v0)

private theorem s175 (v0 v100 v101 : L) :
    ((v100 * (v101 * v0)) * (loopInv v101)) = ((v100 * v101) * (v0 * (loopInv v101))) :=
  (congrArg (fun slot : L => ((v100 * (v101 * slot)) * (loopInv v101))) (loopInv_mul_cancel_right
      v0 v101)).symm.trans (s11 q v100 (v0 * (loopInv v101)) v101)

private theorem s176 (v1 v2 v101 : L) :
    (((loopInv v1) * v101) * ((v1 * (v2 * v1)) * (loopInv v1))) = ((loopInv v1) * ((v101 * v1) *
      v2)) :=
  ((s4 q (loopInv v1) v101 (v1 * (v2 * v1))).symm).trans (congrArg (fun slot : L => ((loopInv v1)
      * slot)) (s11 q v101 v2 v1))

private theorem s177 (v0 v1 v2 : L) :
    (((loopInv v0) * v1) * (v0 * ((v2 * v0) * (loopInv v0)))) = ((loopInv v0) * ((v1 * v0) * v2)) :=
  (congrArg (fun slot : L => (((loopInv v0) * v1) * slot)) ((s160 q v0 (v2 *
      v0)).symm)).symm.trans (s176 q v0 v2 v1)

private theorem s178 (v0 v1 v2 : L) :
    (((loopInv v0) * v1) * (v0 * v2)) = ((loopInv v0) * ((v1 * v0) * v2)) :=
  (congrArg (fun slot : L => (((loopInv v0) * v1) * (v0 * slot))) (mul_loopInv_cancel_right v2
      v0)).symm.trans (s177 q v0 v1 v2)

private theorem s179 (v100 v102 : L) :
    ((v100 * ((loopInv q.c) * ((loopInv q.c) * v102))) * (loopInv (loopInv q.c))) = ((v100 *
      (loopInv q.c)) * v102) :=
  (congrArg (fun slot : L => ((v100 * ((loopInv q.c) * slot)) * (loopInv (loopInv q.c)))) (s105 q
      v102).symm).symm.trans (s11 q v100 v102 (loopInv q.c))

private theorem s180 (v0 v1 : L) :
    ((v0 * ((loopInv q.c) * ((loopInv q.c) * v1))) * q.c) = ((v0 * (loopInv q.c)) * v1) :=
  (congrArg (fun slot : L => ((v0 * ((loopInv q.c) * ((loopInv q.c) * v1))) * slot))
      (loopInv_loopInv q.c)).symm.trans (s179 q v0 v1)

private theorem s181 (v0 v1 : L) :
    (q.c * (v0 * ((loopInv q.c) * ((loopInv q.c) * v1)))) = ((v0 * (loopInv q.c)) * v1) :=
  (q.comm (v0 * ((loopInv q.c) * ((loopInv q.c) * v1)))).symm.symm.trans (s180 q v0 v1)

private theorem s182 (v1 v100 v102 : L) :
    ((v100 * ((q.c * v1) * (v102 * (q.c * v1)))) * (loopInv (q.c * v1))) = ((v100 * (v1 * q.c)) *
      v102) :=
  (s11 q v100 v102 (q.c * v1)).trans (congrArg (fun slot : L => (slot * v102)) ((s134 q v100
      v1).symm))

private theorem s183 (v0 v1 v2 : L) :
    ((v0 * ((q.c * v1) * (v2 * (q.c * v1)))) * ((loopInv v1) * (loopInv q.c))) = ((v0 * (v1 *
      q.c)) * v2) :=
  (congrArg (fun slot : L => ((v0 * ((q.c * v1) * (v2 * (q.c * v1)))) * slot)) (loopInv_mul_rev
      q.c v1)).symm.trans (s182 q v1 v0 v2)

private theorem s184 (v0 v1 v2 : L) :
    ((v0 * (q.c * v1)) * v2) = ((v0 * (v1 * q.c)) * v2) :=
  (s138 q v0 v2 q.c v1).symm.trans (s183 q v0 v1 v2)

private theorem s185 (v0 v101 v102 : L) :
    (((v0 * q.c) * (v101 * (v102 * v101))) * (loopInv v101)) = (((q.c * v0) * v101) * v102) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) ((s164 q (v101 * (v102 * v101))
      v0).symm)).symm.trans (s11 q (q.c * v0) v102 v101)

private theorem s186 (v0 v1 v2 : L) :
    (((v0 * q.c) * v1) * ((v2 * v1) * (loopInv v1))) = (((q.c * v0) * v1) * v2) :=
  (s175 q (v2 * v1) (v0 * q.c) v1).symm.trans (s185 q v0 v1 v2)

private theorem s187 (v0 v1 v2 : L) :
    (((v0 * q.c) * v1) * v2) = (((q.c * v0) * v1) * v2) :=
  (congrArg (fun slot : L => (((v0 * q.c) * v1) * slot)) (mul_loopInv_cancel_right v2
      v1)).symm.trans (s186 q v0 v1 v2)

private theorem s188 (v0 v100 v102 : L) :
    ((v100 * (v0 * v102)) * (loopInv v102)) = ((v100 * v102) * ((loopInv v102) * v0)) :=
  (s12 q v100 v102 (v0 * v102)).trans (congrArg (fun slot : L => ((v100 * v102) * ((loopInv v102)
      * slot))) (mul_loopInv_cancel_right v0 v102))

private theorem s189 (v1 v101 v102 : L) :
    (((v102 * v1) * v101) * (loopInv v102)) = ((v102 * (v1 * v102)) * ((loopInv v102) * (v101 *
      (loopInv v102)))) :=
  (s12 q (v102 * v1) v102 v101).trans (congrArg (fun slot : L => (slot * ((loopInv v102) * (v101
      * (loopInv v102))))) (MoufangLoop.flexible v102 v1))

private theorem s190 (v0 v1 v2 : L) :
    (((v0 * v1) * v2) * (loopInv v0)) = (v0 * (v1 * (v0 * ((loopInv v0) * (v2 * (loopInv v0)))))) :=
  (s189 q v1 v2 v0).trans (s3 q v0 v1 ((loopInv v0) * (v2 * (loopInv v0))))

private theorem s191 (v0 v1 v2 : L) :
    (((v0 * v1) * v2) * (loopInv v0)) = (v0 * (v1 * (v2 * (loopInv v0)))) :=
  (s190 q v0 v1 v2).trans (congrArg (fun slot : L => (v0 * (v1 * slot))) (mul_loopInv_cancel_left
      v0 (v2 * (loopInv v0))))

private theorem s192 (v0 v100 v102 : L) :
    ((v100 * (v0 * (loopInv v102))) * (loopInv v102)) = ((v100 * v102) * ((loopInv v102) * (v0 *
      ((loopInv v102) * (loopInv v102))))) :=
  (s12 q v100 v102 (v0 * (loopInv v102))).trans (congrArg (fun slot : L => ((v100 * v102) *
      ((loopInv v102) * slot))) (rightAlt q v0 (loopInv v102)))

private theorem s193 (v0 v100 v101 : L) :
    ((v100 * (loopInv v101)) * (v101 * v0)) = ((v100 * (v0 * (loopInv v101))) * v101) :=
  (congrArg (fun slot : L => ((v100 * (loopInv v101)) * (v101 * slot))) (loopInv_mul_cancel_right
      v0 v101)).symm.trans ((s13 q v100 v101 (v0 * (loopInv v101))).symm)

private theorem s194 (v1 v101 v102 : L) :
    (((loopInv v101) * (v1 * (loopInv v101))) * (v101 * (v102 * v101))) = ((((loopInv v101) * v1)
      * v102) * v101) :=
  (congrArg (fun slot : L => (slot * (v101 * (v102 * v101)))) (MoufangLoop.flexible (loopInv
      v101) v1)).symm.trans ((s13 q ((loopInv v101) * v1) v101 v102).symm)

private theorem s195 (v0 v1 v2 : L) :
    ((loopInv v0) * (v1 * ((loopInv v0) * (v0 * (v2 * v0))))) = ((((loopInv v0) * v1) * v2) * v0) :=
  (s3 q (loopInv v0) v1 (v0 * (v2 * v0))).symm.trans (s194 q v1 v0 v2)

private theorem s196 (v0 v1 v2 : L) :
    ((loopInv v0) * (v1 * (v2 * v0))) = ((((loopInv v0) * v1) * v2) * v0) :=
  (congrArg (fun slot : L => ((loopInv v0) * (v1 * slot))) (loopInv_mul_cancel_left v0 (v2 *
      v0))).symm.trans (s195 q v0 v1 v2)

private theorem s197 (v101 v102 : L) :
    ((q.c * (loopInv v101)) * (v101 * (v102 * v101))) = ((v102 * q.c) * v101) :=
  ((s13 q q.c v101 v102).symm).trans (congrArg (fun slot : L => (slot * v101)) (q.comm v102))

private theorem s198 (v0 v1 : L) :
    ((loopInv v0) * ((v0 * q.c) * ((loopInv v0) * (v0 * (v1 * v0))))) = ((v1 * q.c) * v0) :=
  (s124 q v0 (v0 * (v1 * v0))).symm.trans (s197 q v0 v1)

private theorem s199 (v0 v1 : L) :
    ((loopInv v0) * ((v0 * q.c) * (v1 * v0))) = ((v1 * q.c) * v0) :=
  (congrArg (fun slot : L => ((loopInv v0) * ((v0 * q.c) * slot))) (loopInv_mul_cancel_left v0
      (v1 * v0))).symm.trans (s198 q v0 v1)

private theorem s200 (v100 : L) :
    ((loopInv v100) * ((loopInv q.c) * (v100 * v100))) = ((loopInv q.c) * v100) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (s136 q v100).symm).symm.trans
      (loopInv_mul_cancel_left v100 ((loopInv q.c) * v100))

private theorem s201 (v1 : L) :
    ((loopInv q.c) * ((v1 * q.c) * (q.c * v1))) = ((v1 * q.c) * ((loopInv q.c) * (v1 * q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s134 q (v1 * q.c)
      v1).symm).symm).symm.trans (s136 q (v1 * q.c))

private theorem s202 (v0 : L) :
    ((loopInv q.c) * (v0 * (q.c * (q.c * v0)))) = ((v0 * q.c) * ((loopInv q.c) * (v0 * q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (s98 q v0 q.c)).symm.trans (s201 q v0)

private theorem s203 (v0 : L) :
    ((loopInv q.c) * (v0 * (q.c * (q.c * v0)))) = ((v0 * q.c) * v0) :=
  (s202 q v0).trans (congrArg (fun slot : L => ((v0 * q.c) * slot)) (s34 q v0))

private theorem s204 (v0 : L) :
    ((loopInv q.c) * (v0 * (q.c * (q.c * v0)))) = (v0 * (q.c * v0)) :=
  (s203 q v0).trans (MoufangLoop.flexible v0 q.c)

private theorem s205 (v0 v2 : L) :
    (v0 * ((loopInv (loopInv v2)) * (loopInv q.c))) = (v0 * ((loopInv q.c) * v2)) :=
  (congrArg (fun slot : L => (slot * ((loopInv (loopInv v2)) * (loopInv q.c)))) (s137 q q.c v0
      v2)).symm.trans (s139 q (v0 * ((loopInv q.c) * v2)) (loopInv v2))

private theorem s206 (v0 v1 : L) :
    (v0 * (v1 * (loopInv q.c))) = (v0 * ((loopInv q.c) * v1)) :=
  (congrArg (fun slot : L => (v0 * (slot * (loopInv q.c)))) (loopInv_loopInv v1)).symm.trans
      (s205 q v0 v1)

private theorem s207 (v0 v101 v102 : L) :
    ((v0 * (v0 * (loopInv v101))) * v102) = ((v0 * (loopInv v101)) * (v101 * ((v0 * (loopInv
      v101)) * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) ((s16 q v0 v101).symm)).symm.trans (s3 q (v0 *
      (loopInv v101)) v101 v102)

private theorem s208 (v0 v100 : L) :
    ((v100 * ((v0 * (loopInv v100)) * v100)) * (v0 * (loopInv v100))) = (v100 * (v0 * (v0 *
      (loopInv v100)))) :=
  (s3 q v100 (v0 * (loopInv v100)) (v0 * (loopInv v100))).trans (congrArg (fun slot : L => (v100
      * slot)) ((s16 q v0 v100).symm))

private theorem s209 (v0 v1 : L) :
    ((v0 * v1) * (v1 * (loopInv v0))) = (v0 * (v1 * (v1 * (loopInv v0)))) :=
  (congrArg (fun slot : L => ((v0 * slot) * (v1 * (loopInv v0)))) (loopInv_mul_cancel_right v1
      v0)).symm.trans (s208 q v1 v0)

private theorem s213 (v100 v101 : L) :
    ((v100 * v101) * (v100 * (v100 * q.c))) = (v100 * ((v101 * (v100 * q.c)) * v100)) :=
  (congrArg (fun slot : L => ((v100 * v101) * (v100 * slot))) (q.comm v100)).symm.trans ((s19 q
      v100 v101 q.c).symm)

private theorem s214 (v100 v101 : L) :
    ((v100 * v101) * (q.c * (v100 * v100))) = (v100 * ((v101 * (v100 * q.c)) * v100)) :=
  (congrArg (fun slot : L => ((v100 * v101) * slot)) (s47 q v100).symm).symm.trans ((s19 q v100
      v101 q.c).symm)

private theorem s215 (v1 v100 : L) :
    ((q.c * v100) * (v1 * (loopInv q.c))) = ((v100 * q.c) * ((loopInv q.c) * v1)) :=
  ((s206 q (q.c * v100) v1).symm).symm.trans ((s164 q ((loopInv q.c) * v1) v100).symm)

private theorem s216 :
    ((loopInv ((q.c * q.a) * q.b)) * (q.c * (q.a * q.b))) = (loopInv q.d) :=
  (congrArg (fun slot : L => ((loopInv ((q.c * q.a) * q.b)) * slot)) (s66 q)).symm.trans
      (loopInv_mul_cancel_left ((q.c * q.a) * q.b) (loopInv q.d))

private theorem s217 :
    (((loopInv q.b) * (loopInv (q.c * q.a))) * (q.c * (q.a * q.b))) = (loopInv q.d) :=
  (congrArg (fun slot : L => (slot * (q.c * (q.a * q.b)))) (loopInv_mul_rev (q.c * q.a)
      q.b)).symm.trans (s216 q)

private theorem s218 :
    (((loopInv q.b) * ((loopInv q.a) * (loopInv q.c))) * (q.c * (q.a * q.b))) = (loopInv q.d) :=
  (congrArg (fun slot : L => (((loopInv q.b) * slot) * (q.c * (q.a * q.b)))) (loopInv_mul_rev q.c
      q.a)).symm.trans (s217 q)

private theorem s219 :
    (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) = (loopInv q.d) :=
  (congrArg (fun slot : L => (((loopInv q.b) * slot) * (q.c * (q.a * q.b)))) (s105 q (loopInv
      q.a)).symm).symm.trans (s218 q)

private theorem s220 (v0 : L) :
    (((loopInv q.c) * v0) * ((loopInv ((loopInv q.c) * (v0 * v0))) * (loopInv ((loopInv q.c) *
      (v0 * v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (slot * ((loopInv ((loopInv q.c) * (v0 * v0))) * (loopInv ((loopInv
      q.c) * (v0 * v0)))))) (s200 q v0)).symm.trans ((s24 q (loopInv v0) ((loopInv q.c) * (v0 *
      v0))).symm)

private theorem s221 (v0 : L) :
    (((loopInv q.c) * v0) * (((loopInv (v0 * v0)) * (loopInv (loopInv q.c))) * (loopInv ((loopInv
      q.c) * (v0 * v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * (slot * (loopInv ((loopInv q.c) * (v0 *
      v0)))))) (loopInv_mul_rev (loopInv q.c) (v0 * v0))).symm.trans (s220 q v0)

private theorem s222 (v0 : L) :
    (((loopInv q.c) * v0) * ((((loopInv v0) * (loopInv v0)) * (loopInv (loopInv q.c))) * (loopInv
      ((loopInv q.c) * (v0 * v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((slot * (loopInv (loopInv q.c))) * (loopInv
      ((loopInv q.c) * (v0 * v0)))))) (loopInv_mul_rev v0 v0)).symm.trans (s221 q v0)

private theorem s223 (v0 : L) :
    (((loopInv q.c) * v0) * ((((loopInv v0) * (loopInv v0)) * q.c) * (loopInv ((loopInv q.c) *
      (v0 * v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((((loopInv v0) * (loopInv v0)) * slot) *
      (loopInv ((loopInv q.c) * (v0 * v0)))))) (loopInv_loopInv q.c)).symm.trans (s222 q v0)

private theorem s224 (v0 : L) :
    (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) * (loopInv ((loopInv q.c) *
      (v0 * v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * (slot * (loopInv ((loopInv q.c) * (v0 *
      v0)))))) (q.comm ((loopInv v0) * (loopInv v0))).symm).symm.trans (s223 q v0)

private theorem s225 (v0 : L) :
    (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) * ((loopInv (v0 * v0)) *
      (loopInv (loopInv q.c))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) *
      slot))) (loopInv_mul_rev (loopInv q.c) (v0 * v0))).symm.trans (s224 q v0)

private theorem s226 (v0 : L) :
    (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) * (((loopInv v0) * (loopInv
      v0)) * (loopInv (loopInv q.c))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0))))
      :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) *
      (slot * (loopInv (loopInv q.c)))))) (loopInv_mul_rev v0 v0)).symm.trans (s225 q v0)

private theorem s227 (v0 : L) :
    (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) * (((loopInv v0) * (loopInv
      v0)) * q.c))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) *
      (((loopInv v0) * (loopInv v0)) * slot)))) (loopInv_loopInv q.c)).symm.trans (s226 q v0)

private theorem s228 (v0 : L) :
    (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) * (q.c * ((loopInv v0) *
      (loopInv v0))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * ((q.c * ((loopInv v0) * (loopInv v0))) *
      slot))) (q.comm ((loopInv v0) * (loopInv v0))).symm).symm.trans (s227 q v0)

private theorem s229 (v0 : L) :
    (((loopInv q.c) * v0) * (q.c * (((loopInv v0) * (loopInv v0)) * (q.c * ((loopInv v0) *
      (loopInv v0)))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * slot)) ((s168 q q.c ((loopInv v0) * (loopInv
      v0))).symm)).symm.trans (s228 q v0)

private theorem s230 (v0 : L) :
    (((loopInv q.c) * v0) * (q.c * (q.c * (((loopInv v0) * (loopInv v0)) * ((loopInv v0) *
      (loopInv v0)))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * (q.c * slot))) (s47 q ((loopInv v0) *
      (loopInv v0))).symm).symm.trans (s229 q v0)

private theorem s231 (v0 : L) :
    (((loopInv q.c) * v0) * (q.c * (q.c * ((loopInv v0) * ((loopInv v0) * ((loopInv v0) *
      (loopInv v0))))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => (((loopInv q.c) * v0) * (q.c * (q.c * slot)))) (leftAlt q (loopInv
      v0) ((loopInv v0) * (loopInv v0)))).symm.trans (s230 q v0)

private theorem s232 (v0 : L) :
    ((loopInv q.c) * ((q.c * v0) * ((loopInv q.c) * (q.c * (q.c * ((loopInv v0) * ((loopInv v0) *
      ((loopInv v0) * (loopInv v0))))))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 *
      v0)))) :=
  (s128 q v0 (q.c * (q.c * ((loopInv v0) * ((loopInv v0) * ((loopInv v0) * (loopInv
      v0))))))).symm.trans (s231 q v0)

private theorem s233 (v0 : L) :
    ((loopInv q.c) * ((q.c * v0) * (q.c * ((loopInv v0) * ((loopInv v0) * ((loopInv v0) *
      (loopInv v0))))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * ((q.c * v0) * slot))) (loopInv_mul_cancel_left q.c
      (q.c * ((loopInv v0) * ((loopInv v0) * ((loopInv v0) * (loopInv v0))))))).symm.trans (s232
      q v0)

private theorem s234 (v0 : L) :
    ((loopInv q.c) * (q.c * (q.c * (v0 * ((loopInv v0) * ((loopInv v0) * ((loopInv v0) * (loopInv
      v0)))))))) = ((loopInv v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s1 q v0 ((loopInv v0) * ((loopInv v0) *
      ((loopInv v0) * (loopInv v0))))).symm)).symm.trans (s233 q v0)

private theorem s235 (v0 : L) :
    ((loopInv q.c) * (q.c * (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))))) = ((loopInv
      v0) * (loopInv ((loopInv q.c) * (v0 * v0)))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * (q.c * (q.c * slot)))) (mul_loopInv_cancel_left v0
      ((loopInv v0) * ((loopInv v0) * (loopInv v0))))).symm.trans (s234 q v0)

private theorem s236 (v0 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))) = ((loopInv v0) * (loopInv ((loopInv
      q.c) * (v0 * v0)))) :=
  (loopInv_mul_cancel_left q.c (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0))))).symm.trans
      (s235 q v0)

private theorem s237 (v0 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))) = ((loopInv v0) * ((loopInv (v0 * v0))
      * (loopInv (loopInv q.c)))) :=
  (s236 q v0).trans (congrArg (fun slot : L => ((loopInv v0) * slot)) (loopInv_mul_rev (loopInv
      q.c) (v0 * v0)))

private theorem s238 (v0 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))) = ((loopInv v0) * (((loopInv v0) *
      (loopInv v0)) * (loopInv (loopInv q.c)))) :=
  (s237 q v0).trans (congrArg (fun slot : L => ((loopInv v0) * (slot * (loopInv (loopInv q.c)))))
      (loopInv_mul_rev v0 v0))

private theorem s239 (v0 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))) = ((loopInv v0) * (((loopInv v0) *
      (loopInv v0)) * q.c)) :=
  (s238 q v0).trans (congrArg (fun slot : L => ((loopInv v0) * (((loopInv v0) * (loopInv v0)) *
      slot))) (loopInv_loopInv q.c))

private theorem s240 (v0 : L) :
    (q.c * ((loopInv v0) * ((loopInv v0) * (loopInv v0)))) = ((loopInv v0) * (q.c * ((loopInv v0)
      * (loopInv v0)))) :=
  (s239 q v0).trans (congrArg (fun slot : L => ((loopInv v0) * slot)) (q.comm ((loopInv v0) *
      (loopInv v0))).symm)

private theorem s241 (v101 v102 : L) :
    ((((v102 * v101) * (v101 * v101)) * v102) * v101) = ((v102 * v101) * ((v101 * v101) * (v102 *
      v101))) :=
  (s25 q (v102 * v101) v101 v102).trans ((s4 q (v102 * v101) v101 v101).symm)

private theorem s242 (v0 v1 : L) :
    (((v0 * (v1 * (v1 * v1))) * v0) * v1) = ((v0 * v1) * ((v1 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => ((slot * v0) * v1)) (s27 q v0 v1)).symm.trans (s241 q v1 v0)

private theorem s243 (v0 v1 : L) :
    ((v0 * ((v1 * (v1 * v1)) * v0)) * v1) = ((v0 * v1) * ((v1 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * v1)) (MoufangLoop.flexible v0 (v1 * (v1 * v1)))).symm.trans
      (s242 q v0 v1)

private theorem s244 (v0 v1 : L) :
    ((v0 * (v1 * (v1 * (v1 * v0)))) * v1) = ((v0 * v1) * ((v1 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => ((v0 * slot) * v1)) (s3 q v1 v1 v0)).symm.trans (s243 q v0 v1)

private theorem s245 (v0 v1 : L) :
    (v0 * (v1 * (v1 * (v1 * (v0 * v1))))) = ((v0 * v1) * ((v1 * v1) * (v0 * v1))) :=
  (s85 q v0 v1 v1 v1).symm.trans (s244 q v0 v1)

private theorem s246 (v0 v1 : L) :
    (v0 * (v1 * (v1 * (v1 * (v0 * v1))))) = ((v0 * v1) * (v1 * (v1 * (v0 * v1)))) :=
  (s245 q v0 v1).trans (congrArg (fun slot : L => ((v0 * v1) * slot)) (leftAlt q v1 (v0 * v1)))

private theorem s247 (v0 v1 : L) :
    (((v0 * (v0 * v1)) * (v0 * v0)) * (loopInv v1)) = ((v0 * (v0 * v1)) * ((v0 * (v0 * v1)) *
      ((loopInv v1) * (loopInv v1)))) :=
  (congrArg (fun slot : L => (((v0 * (v0 * v1)) * slot) * (loopInv v1))) (s22 q v0
      v1)).symm.trans (s33 q (v0 * (v0 * v1)) (loopInv v1))

private theorem s248 (v0 v1 : L) :
    ((v0 * ((v0 * v1) * (v0 * v0))) * (loopInv v1)) = ((v0 * (v0 * v1)) * ((v0 * (v0 * v1)) *
      ((loopInv v1) * (loopInv v1)))) :=
  (congrArg (fun slot : L => (slot * (loopInv v1))) ((s31 q v0 (v0 * v1)).symm)).symm.trans (s247
      q v0 v1)

private theorem s249 (v0 v1 : L) :
    ((v0 * (v0 * (v1 * (v0 * v0)))) * (loopInv v1)) = ((v0 * (v0 * v1)) * ((v0 * (v0 * v1)) *
      ((loopInv v1) * (loopInv v1)))) :=
  (congrArg (fun slot : L => ((v0 * slot) * (loopInv v1))) ((s31 q v0 v1).symm)).symm.trans (s248
      q v0 v1)

private theorem s250 (v0 v1 : L) :
    (v0 * (v0 * (v1 * (v0 * (v0 * (loopInv v1)))))) = ((v0 * (v0 * v1)) * ((v0 * (v0 * v1)) *
      ((loopInv v1) * (loopInv v1)))) :=
  (s85 q v0 v0 v1 (loopInv v1)).symm.trans (s249 q v0 v1)

private theorem s251 (v0 v1 : L) :
    (v0 * (v0 * (v1 * (v0 * (v0 * (loopInv v1)))))) = ((v0 * (v0 * v1)) * (v0 * (v0 * (loopInv
      v1)))) :=
  (s250 q v0 v1).trans (congrArg (fun slot : L => ((v0 * (v0 * v1)) * slot)) ((s170 q v0 v1).symm))

private theorem s252 (v1 v101 : L) :
    ((q.c * (v101 * (v1 * v101))) * v101) = ((v101 * v1) * (v101 * (v101 * q.c))) :=
  (congrArg (fun slot : L => ((q.c * slot) * v101)) (MoufangLoop.flexible v101 v1)).symm.trans
      (s41 q (v101 * v1) v101)

private theorem s253 (v100 v102 : L) :
    (((v100 * q.c) * v102) * q.c) = (q.c * ((q.c * v100) * v102)) :=
  (MoufangLoop.moufang_right q.c v102 v100).trans (s43 q v100 v102).symm

private theorem s254 (v0 v1 : L) :
    (q.c * ((v0 * q.c) * v1)) = (q.c * ((q.c * v0) * v1)) :=
  (q.comm ((v0 * q.c) * v1)).symm.symm.trans (s253 q v0 v1)

private theorem s255 (v0 v1 : L) :
    (v0 * (q.c * (q.c * v1))) = (q.c * ((q.c * v0) * v1)) :=
  (s45 q v0 v1).symm.trans (s254 q v0 v1)

private theorem s256 (v2 v100 : L) :
    (q.c * (v100 * ((q.c * v2) * v100))) = (v100 * (q.c * (q.c * (v2 * v100)))) :=
  (congrArg (fun slot : L => (q.c * slot)) ((s4 q v100 q.c v2).symm)).symm.trans (s45 q v100 (v2
      * v100))

private theorem s257 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * v0))) = (v0 * (q.c * (q.c * (v1 * v0)))) :=
  (s86 q v0 v1).trans (s256 q v1 v0)

private theorem s258 (v1 v101 : L) :
    ((q.c * (q.c * (v101 * v1))) * v101) = (q.c * (v101 * ((v1 * q.c) * v101))) :=
  (congrArg (fun slot : L => (slot * v101)) (s53 q v101 v1)).symm.trans
      (MoufangLoop.moufang_right v101 (v1 * q.c) q.c)

private theorem s259 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * v0))) = (q.c * (v0 * ((v1 * q.c) * v0))) :=
  (s80 q (v0 * v1) v0).symm.trans (s258 q v1 v0)

private theorem s260 (v0 v1 : L) :
    (v0 * (q.c * (q.c * (v1 * v0)))) = (q.c * (v0 * ((v1 * q.c) * v0))) :=
  (s257 q v0 v1).symm.trans (s259 q v0 v1)

private theorem s261 (v1 v101 : L) :
    ((q.c * (q.c * (v101 * v1))) * (v101 * v101)) = ((q.c * (v101 * ((v1 * q.c) * v101))) * v101) :=
  (congrArg (fun slot : L => (slot * (v101 * v101))) (s53 q v101 v1)).symm.trans ((s28 q q.c (v1
      * q.c) v101).symm)

private theorem s262 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * (v0 * v0)))) = ((q.c * (v0 * ((v1 * q.c) * v0))) * v0) :=
  (s80 q (v0 * v1) (v0 * v0)).symm.trans (s261 q v1 v0)

private theorem s263 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * (v0 * v0)))) = ((v0 * (q.c * (q.c * (v1 * v0)))) * v0) :=
  (s262 q v0 v1).trans (congrArg (fun slot : L => (slot * v0)) ((s260 q v0 v1).symm))

private theorem s264 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * (v0 * v0)))) = (v0 * ((q.c * (q.c * (v1 * v0))) * v0)) :=
  (s263 q v0 v1).trans (MoufangLoop.flexible v0 (q.c * (q.c * (v1 * v0))))

private theorem s265 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * (v0 * v0)))) = (v0 * (q.c * ((v1 * v0) * (q.c * v0)))) :=
  (s264 q v0 v1).trans (congrArg (fun slot : L => (v0 * slot)) (s80 q (v1 * v0) v0))

private theorem s266 (v0 v1 : L) :
    (q.c * ((v0 * v1) * (q.c * (v0 * v0)))) = (v0 * (v1 * (v0 * (q.c * (q.c * v0))))) :=
  (s265 q v0 v1).trans (congrArg (fun slot : L => (v0 * slot)) (s146 q v1 v0))

private theorem s267 (v0 v1 : L) :
    (((q.c * v0) * v1) * (loopInv q.c)) = (q.c * ((q.c * (v0 * ((loopInv q.c) * v1))) * (loopInv
      q.c))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) (s50 q v1 v0).symm).symm.trans ((s160 q q.c
      (q.c * (v0 * ((loopInv q.c) * v1)))).symm)

private theorem s268 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = (q.c * ((q.c * (v0 * ((loopInv q.c) * v1))) * (loopInv
      q.c))) :=
  (s191 q q.c v0 v1).symm.trans (s267 q v0 v1)

private theorem s269 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = (q.c * ((loopInv q.c) * (q.c * (v0 * ((loopInv q.c) *
      v1))))) :=
  (s268 q v0 v1).trans (congrArg (fun slot : L => (q.c * slot)) (s105 q (q.c * (v0 * ((loopInv
      q.c) * v1)))).symm)

private theorem s270 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = (q.c * (v0 * ((loopInv q.c) * v1))) :=
  (s269 q v0 v1).trans (congrArg (fun slot : L => (q.c * slot)) (loopInv_mul_cancel_left q.c (v0
      * ((loopInv q.c) * v1))))

private theorem s271 (v101 v102 : L) :
    ((q.c * (q.c * (v101 * ((loopInv q.c) * v102)))) * (v101 * v101)) = ((q.c * (v101 * (v102 *
      v101))) * v101) :=
  (congrArg (fun slot : L => (slot * (v101 * v101))) (s50 q v102 v101)).symm.trans ((s28 q q.c
      v102 v101).symm)

private theorem s272 (v0 v1 : L) :
    (q.c * ((v0 * ((loopInv q.c) * v1)) * (q.c * (v0 * v0)))) = ((q.c * (v0 * (v1 * v0))) * v0) :=
  (s80 q (v0 * ((loopInv q.c) * v1)) (v0 * v0)).symm.trans (s271 q v0 v1)

private theorem s273 (v0 v1 : L) :
    (v0 * (((loopInv q.c) * v1) * (v0 * (q.c * (q.c * v0))))) = ((q.c * (v0 * (v1 * v0))) * v0) :=
  (s266 q v0 ((loopInv q.c) * v1)).symm.trans (s272 q v0 v1)

private theorem s274 (v0 v1 : L) :
    (v0 * ((loopInv q.c) * ((q.c * v1) * ((loopInv q.c) * (v0 * (q.c * (q.c * v0))))))) = ((q.c *
      (v0 * (v1 * v0))) * v0) :=
  (congrArg (fun slot : L => (v0 * slot)) (s128 q v1 (v0 * (q.c * (q.c * v0))))).symm.trans (s273
      q v0 v1)

private theorem s275 (v0 v1 : L) :
    (v0 * ((loopInv q.c) * ((q.c * v1) * (v0 * (q.c * v0))))) = ((q.c * (v0 * (v1 * v0))) * v0) :=
  (congrArg (fun slot : L => (v0 * ((loopInv q.c) * ((q.c * v1) * slot)))) (s204 q
      v0)).symm.trans (s274 q v0 v1)

private theorem s276 (v0 v1 : L) :
    (v0 * ((loopInv q.c) * (q.c * (q.c * (v1 * (v0 * v0)))))) = ((q.c * (v0 * (v1 * v0))) * v0) :=
  (congrArg (fun slot : L => (v0 * ((loopInv q.c) * slot))) (s140 q v0 v1)).symm.trans (s275 q v0
      v1)

private theorem s277 (v0 v1 : L) :
    (v0 * (q.c * (v1 * (v0 * v0)))) = ((q.c * (v0 * (v1 * v0))) * v0) :=
  (congrArg (fun slot : L => (v0 * slot)) (loopInv_mul_cancel_left q.c (q.c * (v1 * (v0 *
      v0))))).symm.trans (s276 q v0 v1)

private theorem s278 (v0 v1 : L) :
    (v0 * (q.c * (v1 * (v0 * v0)))) = ((v0 * v1) * (v0 * (v0 * q.c))) :=
  (s277 q v0 v1).trans (s252 q v1 v0)

private theorem s279 (v0 v1 v100 : L) :
    (q.c * ((v100 * q.c) * (q.c * (v0 * ((loopInv q.c) * v1))))) = (v100 * (q.c * ((q.c * v0) *
      v1))) :=
  (s45 q v100 (q.c * (v0 * ((loopInv q.c) * v1)))).trans (congrArg (fun slot : L => (v100 * (q.c
      * slot))) (s50 q v1 v0).symm)

private theorem s280 (v0 v1 v2 : L) :
    (q.c * (q.c * (q.c * (v0 * (v1 * ((loopInv q.c) * v2)))))) = (v0 * (q.c * ((q.c * v1) * v2))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s52 q v0 (v1 * ((loopInv q.c) * v2)))).symm.trans
      (s279 q v1 v2 v0)

private theorem s281 (v0 v1 v2 : L) :
    (q.c * (q.c * (q.c * (v0 * (v1 * ((loopInv q.c) * v2)))))) = (v0 * (v1 * (q.c * (q.c * v2)))) :=
  (s280 q v0 v1 v2).trans (congrArg (fun slot : L => (v0 * slot)) ((s255 q v1 v2).symm))

private theorem s282 (v0 v1 : L) :
    (v0 * (q.c * (v1 * (v0 * v0)))) = (v0 * ((v1 * (v0 * q.c)) * v0)) :=
  ((s278 q v0 v1).symm).symm.trans (s213 q v0 v1)

private theorem s283 (v0 v1 : L) :
    ((v0 * v1) * (q.c * (v0 * v0))) = (v0 * (q.c * (v1 * (v0 * v0)))) :=
  (s214 q v0 v1).trans ((s282 q v0 v1).symm)

private theorem s284 (v1 v100 : L) :
    ((q.c * (v100 * (v1 * v100))) * (loopInv v100)) = (v100 * ((v1 * (v100 * q.c)) * (loopInv
      v100))) :=
  (congrArg (fun slot : L => (slot * (loopInv v100))) (s79 q v100 v1).symm).symm.trans ((s160 q
      v100 (v1 * (v100 * q.c))).symm)

private theorem s285 (v0 v1 : L) :
    ((q.c * v0) * ((v1 * v0) * (loopInv v0))) = (v0 * ((v1 * (v0 * q.c)) * (loopInv v0))) :=
  (s175 q (v1 * v0) q.c v0).symm.trans (s284 q v1 v0)

private theorem s286 (v0 v1 : L) :
    ((q.c * v0) * v1) = (v0 * ((v1 * (v0 * q.c)) * (loopInv v0))) :=
  (congrArg (fun slot : L => ((q.c * v0) * slot)) (mul_loopInv_cancel_right v1 v0)).symm.trans
      (s285 q v0 v1)

private theorem s287 (v0 v1 : L) :
    ((q.c * v0) * v1) = (v0 * ((v1 * v0) * (q.c * (loopInv v0)))) :=
  (s286 q v0 v1).trans (congrArg (fun slot : L => (v0 * slot)) (s175 q q.c v1 v0))

private theorem s288 (v0 v1 : L) :
    ((loopInv q.c) * (v0 * (v1 * (q.c * v0)))) = (v0 * (v1 * v0)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (s82 q v0 v1)).symm.trans
      (loopInv_mul_cancel_left q.c (v0 * (v1 * v0)))

private theorem s289 (v1 v100 : L) :
    (v1 * (v100 * q.c)) = (v100 * ((((loopInv v100) * v1) * q.c) * v100)) :=
  (congrArg (fun slot : L => (slot * (v100 * q.c))) (mul_loopInv_cancel_left v100 v1)).symm.trans
      (s100 q v100 ((loopInv v100) * v1))

private theorem s290 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = (v1 * ((q.c * ((loopInv v1) * v0)) * v1)) :=
  (s289 q v0 v1).trans (congrArg (fun slot : L => (v1 * (slot * v1))) (q.comm ((loopInv v1) *
      v0)).symm)

private theorem s291 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = (v1 * ((q.c * (loopInv v1)) * (v0 * v1))) :=
  (s290 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) (s174 q q.c v1 v0))

private theorem s292 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = (v1 * ((loopInv v1) * ((v1 * q.c) * ((loopInv v1) * (v0 * v1))))) :=
  (s291 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) (s124 q v1 (v0 * v1)))

private theorem s293 (v0 v1 : L) :
    (v0 * (v1 * q.c)) = ((v1 * q.c) * ((loopInv v1) * (v0 * v1))) :=
  (s292 q v0 v1).trans (mul_loopInv_cancel_left v1 ((v1 * q.c) * ((loopInv v1) * (v0 * v1))))

private theorem s294 (v1 v100 : L) :
    (v1 * (q.c * v100)) = (v100 * ((q.c * ((loopInv v100) * v1)) * v100)) :=
  (congrArg (fun slot : L => (slot * (q.c * v100))) (mul_loopInv_cancel_left v100 v1)).symm.trans
      (s101 q v100 ((loopInv v100) * v1))

private theorem s295 (v0 v1 : L) :
    (v0 * (q.c * v1)) = (v1 * ((q.c * (loopInv v1)) * (v0 * v1))) :=
  (s294 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) (s174 q q.c v1 v0))

private theorem s296 (v0 v1 : L) :
    (v0 * (q.c * v1)) = (v1 * ((loopInv v1) * ((v1 * q.c) * ((loopInv v1) * (v0 * v1))))) :=
  (s295 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) (s124 q v1 (v0 * v1)))

private theorem s297 (v0 v1 : L) :
    (v0 * (q.c * v1)) = ((v1 * q.c) * ((loopInv v1) * (v0 * v1))) :=
  (s296 q v0 v1).trans (mul_loopInv_cancel_left v1 ((v1 * q.c) * ((loopInv v1) * (v0 * v1))))

private theorem s298 (v1 v100 : L) :
    ((loopInv v100) * ((v100 * q.c) * v1)) = (v100 * (q.c * ((loopInv v100) * v1))) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) ((s56 q v1 v100).symm)).symm.trans
      (loopInv_mul_cancel_left v100 (v100 * (q.c * ((loopInv v100) * v1))))

private theorem s299 (v1 v100 : L) :
    (v100 * (((loopInv v100) * q.c) * v1)) = ((loopInv v100) * (q.c * ((loopInv (loopInv v100)) *
      v1))) :=
  (congrArg (fun slot : L => (v100 * slot)) ((s56 q v1 (loopInv v100)).symm)).symm.trans
      (mul_loopInv_cancel_left v100 ((loopInv v100) * (q.c * ((loopInv (loopInv v100)) * v1))))

private theorem s300 (v0 v1 : L) :
    (v0 * ((q.c * (loopInv v0)) * v1)) = ((loopInv v0) * (q.c * ((loopInv (loopInv v0)) * v1))) :=
  (congrArg (fun slot : L => (v0 * (slot * v1))) (q.comm (loopInv v0)).symm).symm.trans (s299 q
      v1 v0)

private theorem s301 (v0 v1 : L) :
    (v0 * ((loopInv v0) * ((v0 * q.c) * ((loopInv v0) * v1)))) = ((loopInv v0) * (q.c * ((loopInv
      (loopInv v0)) * v1))) :=
  (congrArg (fun slot : L => (v0 * slot)) (s124 q v0 v1)).symm.trans (s300 q v0 v1)

private theorem s302 (v0 v1 : L) :
    (v0 * (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * v1))))) = ((loopInv v0) * (q.c * ((loopInv
      (loopInv v0)) * v1))) :=
  (congrArg (fun slot : L => (v0 * slot)) (s298 q ((loopInv v0) * v1) v0)).symm.trans (s301 q v0 v1)

private theorem s303 (v0 v1 : L) :
    ((v0 * q.c) * ((loopInv v0) * v1)) = ((loopInv v0) * (q.c * ((loopInv (loopInv v0)) * v1))) :=
  ((s56 q ((loopInv v0) * v1) v0).symm).symm.trans (s302 q v0 v1)

private theorem s304 (v0 v1 : L) :
    ((v0 * q.c) * ((loopInv v0) * v1)) = ((loopInv v0) * (q.c * (v0 * v1))) :=
  (s303 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v0) * (q.c * (slot * v1))))
      (loopInv_loopInv v0))

private theorem s305 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * (v1 * v0)))) = ((v1 * q.c) * v0) :=
  (s298 q (v1 * v0) v0).symm.trans (s199 q v0 v1)

private theorem s306 (v0 v1 : L) :
    ((q.c * (loopInv v0)) * v1) = (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * v1)))) :=
  (s124 q v0 v1).trans (s298 q ((loopInv v0) * v1) v0)

private theorem s307 (v0 v1 : L) :
    (q.c * (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * v1))))) = ((loopInv v0) * (q.c * (q.c *
      v1))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s298 q ((loopInv v0) * v1) v0)).symm.trans (s126 q v0
      v1)

private theorem s308 (v1 v101 : L) :
    ((q.c * (loopInv v101)) * (v101 * ((v101 * v1) * v101))) = ((v101 * v1) * ((v101 * v1) * (q.c
      * (loopInv v1)))) :=
  ((s13 q q.c v101 (v101 * v1)).symm).trans (s60 q v101 v1)

private theorem s309 (v0 v1 : L) :
    ((q.c * (loopInv v0)) * (v0 * (v0 * (v1 * v0)))) = ((v0 * v1) * ((v0 * v1) * (q.c * (loopInv
      v1)))) :=
  (congrArg (fun slot : L => ((q.c * (loopInv v0)) * (v0 * slot))) (MoufangLoop.flexible v0
      v1)).symm.trans (s308 q v1 v0)

private theorem s310 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * (v0 * (v0 * (v1 * v0))))))) = ((v0 * v1) * ((v0
      * v1) * (q.c * (loopInv v1)))) :=
  (s306 q v0 (v0 * (v0 * (v1 * v0)))).symm.trans (s309 q v0 v1)

private theorem s311 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * (v0 * (v1 * v0))))) = ((v0 * v1) * ((v0 * v1) * (q.c * (loopInv
      v1)))) :=
  (congrArg (fun slot : L => (v0 * (q.c * ((loopInv v0) * slot)))) (loopInv_mul_cancel_left v0
      (v0 * (v1 * v0)))).symm.trans (s310 q v0 v1)

private theorem s312 (v0 v1 : L) :
    (v0 * (q.c * (v1 * v0))) = ((v0 * v1) * ((v0 * v1) * (q.c * (loopInv v1)))) :=
  (congrArg (fun slot : L => (v0 * (q.c * slot))) (loopInv_mul_cancel_left v0 (v1 *
      v0))).symm.trans (s311 q v0 v1)

private theorem s318 (v0 v1 : L) :
    ((q.c * (v0 * v1)) * v0) = (v0 * (q.c * (v1 * v0))) :=
  (s60 q v0 v1).trans ((s312 q v0 v1).symm)

private theorem s319 (v1 v100 : L) :
    (q.c * (v100 * (v100 * (q.c * ((loopInv q.c) * v1))))) = (v100 * ((q.c * v100) * v1)) :=
  (s63 q v100 ((loopInv q.c) * v1)).trans (congrArg (fun slot : L => (v100 * slot)) (s50 q v1
      v100).symm)

private theorem s320 (v0 v1 : L) :
    (q.c * (v0 * (v0 * v1))) = (v0 * ((q.c * v0) * v1)) :=
  (congrArg (fun slot : L => (q.c * (v0 * (v0 * slot)))) (mul_loopInv_cancel_left q.c
      v1)).symm.trans (s319 q v1 v0)

private theorem s321 (v0 v100 : L) :
    ((q.c * v100) * v0) = ((v100 * (v0 * (loopInv v100))) * (q.c * v100)) :=
  (congrArg (fun slot : L => ((q.c * v100) * slot)) (loopInv_mul_cancel_right v0
      v100)).symm.trans ((s150 q v100 (v0 * (loopInv v100))).symm)

private theorem s322 (v0 v100 : L) :
    ((q.c * (v100 * (v0 * (loopInv v100)))) * (v100 * v0)) = ((v100 * (v0 * (loopInv v100))) *
      ((v100 * (v0 * (loopInv v100))) * (q.c * v100))) :=
  (congrArg (fun slot : L => ((q.c * (v100 * (v0 * (loopInv v100)))) * (v100 * slot)))
      (loopInv_mul_cancel_right v0 v100)).symm.trans (s65 q v100 (v0 * (loopInv v100)))

private theorem s323 (v0 v1 : L) :
    ((q.c * (v0 * (v1 * (loopInv v0)))) * (v0 * v1)) = ((v0 * (v1 * (loopInv v0))) * ((q.c * v0)
      * v1)) :=
  (s322 q v1 v0).trans (congrArg (fun slot : L => ((v0 * (v1 * (loopInv v0))) * slot)) ((s321 q
      v1 v0).symm))

private theorem s324 (v0 v1 : L) :
    (q.c * ((v0 * (v1 * q.c)) * ((loopInv q.c) * (loopInv q.c)))) = ((v0 * (q.c * v1)) * (loopInv
      q.c)) :=
  (congrArg (fun slot : L => (q.c * slot)) (s184 q v0 v1 ((loopInv q.c) * (loopInv
      q.c)))).symm.trans (s130 q (v0 * (q.c * v1)))

private theorem s325 (v0 v1 : L) :
    ((v0 * (v1 * q.c)) * (loopInv q.c)) = ((v0 * (q.c * v1)) * (loopInv q.c)) :=
  (s130 q (v0 * (v1 * q.c))).symm.trans (s324 q v0 v1)

private theorem s326 (v0 v1 : L) :
    ((v0 * (v1 * q.c)) * (loopInv q.c)) = ((v0 * q.c) * (v1 * (loopInv q.c))) :=
  (s325 q v0 v1).trans (s175 q v1 v0 q.c)

private theorem s327 (v0 v1 : L) :
    (q.c * (((v0 * q.c) * v1) * ((loopInv q.c) * (loopInv q.c)))) = (((q.c * v0) * v1) * (loopInv
      q.c)) :=
  (congrArg (fun slot : L => (q.c * slot)) ((s187 q v0 v1 ((loopInv q.c) * (loopInv
      q.c))).symm)).symm.trans (s130 q ((q.c * v0) * v1))

private theorem s328 (v0 v1 : L) :
    (((v0 * q.c) * v1) * (loopInv q.c)) = (((q.c * v0) * v1) * (loopInv q.c)) :=
  (s130 q ((v0 * q.c) * v1)).symm.trans (s327 q v0 v1)

private theorem s329 (v0 v1 : L) :
    (((v0 * q.c) * v1) * (loopInv q.c)) = (q.c * (v0 * (v1 * (loopInv q.c)))) :=
  (s328 q v0 v1).trans (s191 q q.c v0 v1)

private theorem s330 (v0 v1 : L) :
    ((q.c * ((v0 * v1) * (loopInv v0))) * (v0 * v1)) = ((v0 * v1) * (q.c * v1)) :=
  (s318 q (v0 * v1) (loopInv v0)).trans (congrArg (fun slot : L => ((v0 * v1) * (q.c * slot)))
      (loopInv_mul_cancel_left v0 v1))

private theorem s331 (v0 v1 : L) :
    ((q.c * (v0 * (v1 * (loopInv v0)))) * (v0 * v1)) = ((v0 * v1) * (q.c * v1)) :=
  (congrArg (fun slot : L => ((q.c * slot) * (v0 * v1))) ((s160 q v0 v1).symm)).symm.trans (s330
      q v0 v1)

private theorem s332 (v0 v1 : L) :
    ((v0 * (v1 * (loopInv v0))) * ((q.c * v0) * v1)) = ((v0 * v1) * (q.c * v1)) :=
  (s323 q v0 v1).symm.trans (s331 q v0 v1)

private theorem s333 (v1 v100 : L) :
    ((q.c * v1) * v100) = (v100 * (q.c * (((loopInv v100) * v1) * v100))) :=
  (congrArg (fun slot : L => ((q.c * slot) * v100)) (mul_loopInv_cancel_left v100 v1)).symm.trans
      (s318 q v100 ((loopInv v100) * v1))

private theorem s334 (v0 v1 : L) :
    ((q.c * v0) * v1) = (v1 * (q.c * ((loopInv v1) * (v0 * v1)))) :=
  (s333 q v0 v1).trans (congrArg (fun slot : L => (v1 * (q.c * slot))) ((s151 q v0 v1).symm))

private theorem s335 (v1 v2 v100 : L) :
    ((loopInv v100) * ((v100 * v1) * v2)) = ((v1 * (loopInv v100)) * (v100 * v2)) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (s74 q v1 v100 v2).symm).symm.trans
      (loopInv_mul_cancel_left v100 ((v1 * (loopInv v100)) * (v100 * v2)))

private theorem s336 (v0 v100 v102 : L) :
    ((loopInv v100) * ((loopInv v0) * ((v100 * v0) * ((loopInv v0) * ((loopInv v100) * v102)))))
      = (((loopInv v100) * (loopInv v0)) * v102) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) ((s72 q v100 v0 ((loopInv v100) *
      v102)).symm).symm).symm.trans ((s72 q (loopInv v0) v100 v102).symm)

private theorem s337 (v101 v102 : L) :
    (((q.c * (v101 * (q.c * v102))) * (loopInv q.c)) * v102) = (q.c * (v101 * (v102 * v102))) :=
  (s76 q q.c v101 v102 (loopInv q.c)).trans (congrArg (fun slot : L => (q.c * (v101 * slot)))
      (s107 q v102))

private theorem s338 (v0 v1 : L) :
    ((q.c * ((v0 * (q.c * v1)) * (loopInv q.c))) * v1) = (q.c * (v0 * (v1 * v1))) :=
  (congrArg (fun slot : L => (slot * v1)) ((s160 q q.c (v0 * (q.c * v1))).symm)).symm.trans (s337
      q v0 v1)

private theorem s339 (v0 v1 : L) :
    ((q.c * ((v0 * q.c) * (v1 * (loopInv q.c)))) * v1) = (q.c * (v0 * (v1 * v1))) :=
  (congrArg (fun slot : L => ((q.c * slot) * v1)) (s175 q v1 v0 q.c)).symm.trans (s338 q v0 v1)

private theorem s340 (v0 v1 : L) :
    ((v0 * (q.c * (q.c * (v1 * (loopInv q.c))))) * v1) = (q.c * (v0 * (v1 * v1))) :=
  (congrArg (fun slot : L => (slot * v1)) (s45 q v0 (v1 * (loopInv q.c)))).symm.trans (s339 q v0 v1)

private theorem s341 (v0 v1 : L) :
    ((v0 * (q.c * v1)) * v1) = (q.c * (v0 * (v1 * v1))) :=
  (congrArg (fun slot : L => ((v0 * (q.c * slot)) * v1)) (s39 q v1)).symm.trans (s340 q v0 v1)

private theorem s342 (v0 v1 : L) :
    ((v0 * (v1 * q.c)) * v1) = (q.c * (v0 * (v1 * v1))) :=
  (congrArg (fun slot : L => ((v0 * slot) * v1)) (q.comm v1)).symm.trans (s341 q v0 v1)

private theorem s343 (v0 v101 : L) :
    ((q.c * (v0 * (v101 * v101))) * ((loopInv v101) * (loopInv v101))) = ((v0 * (q.c * v101)) *
      (loopInv v101)) :=
  (congrArg (fun slot : L => (slot * ((loopInv v101) * (loopInv v101)))) (s341 q v0
      v101)).symm.trans ((s24 q (v0 * (q.c * v101)) v101).symm)

private theorem s344 (v0 v1 : L) :
    (((v0 * v1) * (q.c * (loopInv v1))) * (loopInv v1)) = (q.c * (v0 * (loopInv v1))) :=
  (s341 q (v0 * v1) (loopInv v1)).trans (congrArg (fun slot : L => (q.c * slot)) ((s24 q v0
      v1).symm))

private theorem s345 (v0 v1 : L) :
    (((v0 * v1) * v1) * ((loopInv v1) * (q.c * ((loopInv v1) * (loopInv v1))))) = (q.c * (v0 *
      (loopInv v1))) :=
  (s192 q q.c (v0 * v1) v1).symm.trans (s344 q v0 v1)

private theorem s346 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * ((loopInv v1) * (q.c * ((loopInv v1) * (loopInv v1))))) = (q.c * (v0 *
      (loopInv v1))) :=
  (congrArg (fun slot : L => (slot * ((loopInv v1) * (q.c * ((loopInv v1) * (loopInv v1))))))
      (rightAlt q v0 v1)).symm.trans (s345 q v0 v1)

private theorem s347 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * (q.c * ((loopInv v1) * ((loopInv v1) * (loopInv v1))))) = (q.c * (v0 *
      (loopInv v1))) :=
  (congrArg (fun slot : L => ((v0 * (v1 * v1)) * slot)) ((s240 q v1).symm)).symm.trans (s346 q v0
      v1)

private theorem s348 (v0 v101 : L) :
    ((q.c * (v0 * (v101 * v101))) * ((loopInv v101) * (loopInv v101))) = ((v0 * (v101 * q.c)) *
      (loopInv v101)) :=
  (congrArg (fun slot : L => (slot * ((loopInv v101) * (loopInv v101)))) (s342 q v0
      v101)).symm.trans ((s24 q (v0 * (v101 * q.c)) v101).symm)

private theorem s349 (v0 v1 : L) :
    ((q.c * (v0 * (v1 * v1))) * ((loopInv v1) * (loopInv v1))) = ((v0 * v1) * (q.c * (loopInv
      v1))) :=
  (s348 q v0 v1).trans (s175 q q.c v0 v1)

private theorem s350 (v0 v1 : L) :
    ((v0 * v1) * (q.c * (loopInv v1))) = ((v0 * (q.c * v1)) * (loopInv v1)) :=
  (s349 q v0 v1).symm.trans (s343 q v0 v1)

private theorem s351 (v0 v1 : L) :
    ((v0 * (q.c * v1)) * (v0 * (loopInv q.c))) = (v0 * (v1 * v0)) :=
  (congrArg (fun slot : L => ((v0 * (q.c * v1)) * slot)) (s105 q v0)).symm.trans (s129 q v1 v0)

private theorem s352 (v101 v102 : L) :
    (((loopInv (loopInv q.c)) * ((loopInv v101) * (loopInv v102))) * ((loopInv q.c) * (v102 *
      v101))) = (1 : L) :=
  (congrArg (fun slot : L => (((loopInv (loopInv q.c)) * ((loopInv v101) * (loopInv v102))) *
      slot)) (s105 q (v102 * v101)).symm).symm.trans (s147 q v102 v101 (loopInv q.c))

private theorem s353 (v0 v1 : L) :
    ((q.c * ((loopInv v0) * (loopInv v1))) * ((loopInv q.c) * (v1 * v0))) = (1 : L) :=
  (congrArg (fun slot : L => ((slot * ((loopInv v0) * (loopInv v1))) * ((loopInv q.c) * (v1 *
      v0)))) (loopInv_loopInv q.c)).symm.trans (s352 q v0 v1)

private theorem s354 (v0 v100 : L) :
    ((v100 * (loopInv v0)) * (q.c * v0)) = ((loopInv v0) * (((loopInv (loopInv v0)) * v100) *
      q.c)) :=
  (s161 q v100 (loopInv v0) (q.c * v0)).trans (congrArg (fun slot : L => ((loopInv v0) *
      (((loopInv (loopInv v0)) * v100) * slot))) (s35 q v0))

private theorem s355 (v0 v1 : L) :
    ((v0 * (loopInv v1)) * (q.c * v1)) = ((loopInv v1) * ((v1 * v0) * q.c)) :=
  (s354 q v1 v0).trans (congrArg (fun slot : L => ((loopInv v1) * ((slot * v0) * q.c)))
      (loopInv_loopInv v1))

private theorem s356 (v0 v1 : L) :
    ((v0 * (loopInv v1)) * (q.c * v1)) = ((loopInv v1) * (q.c * (v1 * v0))) :=
  (s355 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v1) * slot)) (q.comm (v1 * v0)).symm)

private theorem s357 (v0 v1 : L) :
    ((v0 * (loopInv v1)) * (q.c * v1)) = ((v1 * q.c) * ((loopInv v1) * v0)) :=
  (s356 q v0 v1).trans ((s304 q v1 v0).symm)

private theorem s358 (v0 v1 v2 : L) :
    ((v0 * v1) * ((loopInv v0) * (((loopInv (loopInv v0)) * v2) * ((loopInv v0) * (v0 * v1))))) =
      (v0 * (v1 * (v2 * v1))) :=
  (congrArg (fun slot : L => ((v0 * v1) * slot)) (s161 q v2 (loopInv v0) (v0 * v1))).symm.trans
      ((s89 q v0 v1 v2).symm)

private theorem s359 (v0 v1 v2 : L) :
    ((v0 * v1) * ((loopInv v0) * ((v0 * v2) * ((loopInv v0) * (v0 * v1))))) = (v0 * (v1 * (v2 *
      v1))) :=
  (congrArg (fun slot : L => ((v0 * v1) * ((loopInv v0) * ((slot * v2) * ((loopInv v0) * (v0 *
      v1)))))) (loopInv_loopInv v0)).symm.trans (s358 q v0 v1 v2)

private theorem s360 (v0 v1 v2 : L) :
    ((v0 * v1) * ((loopInv v0) * ((v0 * v2) * v1))) = (v0 * (v1 * (v2 * v1))) :=
  (congrArg (fun slot : L => ((v0 * v1) * ((loopInv v0) * ((v0 * v2) * slot))))
      (loopInv_mul_cancel_left v0 v1)).symm.trans (s359 q v0 v1 v2)

private theorem s361 :
    ((q.c * (q.a * q.b)) * q.d) = (q.a * ((q.b * q.a) * (q.c * (loopInv q.a)))) :=
  (q.assoc).trans (s287 q q.a q.b)

private theorem s362 :
    ((q.c * q.a) * q.b) = (q.a * ((q.b * q.a) * (q.c * (loopInv q.a)))) :=
  (q.assoc).symm.trans (s361 q)

private theorem s363 (v0 v1 : L) :
    ((q.c * (loopInv v0)) * (v0 * v1)) = ((loopInv v0) * ((v0 * (v1 * (loopInv v0))) * (q.c *
      (loopInv (loopInv v0))))) :=
  (s287 q (loopInv v0) (v0 * v1)).trans (congrArg (fun slot : L => ((loopInv v0) * (slot * (q.c *
      (loopInv (loopInv v0)))))) ((s160 q v0 v1).symm))

private theorem s364 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * (v0 * v1))))) = ((loopInv v0) * ((v0 * (v1 *
      (loopInv v0))) * (q.c * (loopInv (loopInv v0))))) :=
  (s306 q v0 (v0 * v1)).symm.trans (s363 q v0 v1)

private theorem s365 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * v1))) = ((loopInv v0) * ((v0 * (v1 * (loopInv v0))) * (q.c *
      (loopInv (loopInv v0))))) :=
  (congrArg (fun slot : L => (v0 * (q.c * ((loopInv v0) * slot)))) (loopInv_mul_cancel_left v0
      v1)).symm.trans (s364 q v0 v1)

private theorem s366 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * v1))) = ((loopInv v0) * ((v0 * (v1 * (loopInv v0))) * (q.c *
      v0))) :=
  (s365 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v0) * ((v0 * (v1 * (loopInv v0))) *
      (q.c * slot)))) (loopInv_loopInv v0))

private theorem s367 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * v1))) = ((loopInv v0) * ((q.c * v0) * v1)) :=
  (s366 q v0 v1).trans (congrArg (fun slot : L => ((loopInv v0) * slot)) ((s321 q v1 v0).symm))

private theorem s368 (v0 v100 : L) :
    (((v0 * q.c) * v100) * ((loopInv q.c) * v100)) = (v100 * (((loopInv v100) * (v0 * v100)) *
      v100)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * v100))) ((s305 q v100
      v0).symm).symm).symm.trans (s129 q ((loopInv v100) * (v0 * v100)) v100)

private theorem s369 (v0 v1 : L) :
    (((v0 * q.c) * v1) * ((loopInv q.c) * v1)) = (v1 * ((loopInv v1) * ((v0 * v1) * v1))) :=
  (s368 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) ((s151 q (v0 * v1) v1).symm))

private theorem s370 (v0 v1 : L) :
    (((v0 * q.c) * v1) * ((loopInv q.c) * v1)) = (v1 * ((loopInv v1) * (v0 * (v1 * v1)))) :=
  (s369 q v0 v1).trans (congrArg (fun slot : L => (v1 * ((loopInv v1) * slot))) (rightAlt q v0 v1))

private theorem s371 (v0 v1 : L) :
    (((v0 * q.c) * v1) * ((loopInv q.c) * v1)) = (v0 * (v1 * v1)) :=
  (s370 q v0 v1).trans (mul_loopInv_cancel_left v1 (v0 * (v1 * v1)))

private theorem s372 (v0 v1 : L) :
    (((v0 * (v1 * (loopInv v0))) * (v0 * (v1 * (loopInv v0)))) * (q.c * v0)) = ((v0 * (v1 *
      (loopInv v0))) * ((q.c * v0) * v1)) :=
  (leftAlt q (v0 * (v1 * (loopInv v0))) (q.c * v0)).trans (congrArg (fun slot : L => ((v0 * (v1 *
      (loopInv v0))) * slot)) ((s321 q v1 v0).symm))

private theorem s373 (v0 v1 : L) :
    ((v0 * ((v1 * (loopInv v0)) * (v0 * (v1 * (loopInv v0))))) * (q.c * v0)) = ((v0 * (v1 *
      (loopInv v0))) * ((q.c * v0) * v1)) :=
  (congrArg (fun slot : L => (slot * (q.c * v0))) ((s168 q v0 (v1 * (loopInv
      v0))).symm)).symm.trans (s372 q v0 v1)

private theorem s374 (v0 v1 : L) :
    ((v0 * (v1 * (v1 * (loopInv v0)))) * (q.c * v0)) = ((v0 * (v1 * (loopInv v0))) * ((q.c * v0)
      * v1)) :=
  (congrArg (fun slot : L => ((v0 * slot) * (q.c * v0))) ((s16 q v1 v0).symm)).symm.trans (s373 q
      v0 v1)

private theorem s375 (v0 v1 : L) :
    ((v0 * (v1 * (v1 * (loopInv v0)))) * (q.c * v0)) = ((v0 * v1) * (q.c * v1)) :=
  (s374 q v0 v1).trans (s332 q v0 v1)

private theorem s376 (v0 v100 : L) :
    ((v100 * (v0 * (v0 * (loopInv v100)))) * (q.c * v100)) = ((q.c * v100) * (v0 * v0)) :=
  (congrArg (fun slot : L => ((v100 * slot) * (q.c * v100))) (leftAlt q v0 (loopInv
      v100))).symm.trans ((s321 q (v0 * v0) v100).symm)

private theorem s377 (v0 v1 : L) :
    ((v0 * v1) * (q.c * v1)) = ((q.c * v0) * (v1 * v1)) :=
  (s375 q v0 v1).symm.trans (s376 q v1 v0)

private theorem s378 (v0 v100 : L) :
    (((q.c * v0) * v100) * ((loopInv q.c) * v100)) = (v100 * (((loopInv v100) * (v0 * v100)) *
      v100)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * v100))) (s334 q v0 v100).symm).symm.trans
      (s129 q ((loopInv v100) * (v0 * v100)) v100)

private theorem s379 (v0 v1 : L) :
    (((q.c * v0) * v1) * ((loopInv q.c) * v1)) = (v1 * ((loopInv v1) * ((v0 * v1) * v1))) :=
  (s378 q v0 v1).trans (congrArg (fun slot : L => (v1 * slot)) ((s151 q (v0 * v1) v1).symm))

private theorem s380 (v0 v1 : L) :
    (((q.c * v0) * v1) * ((loopInv q.c) * v1)) = (v1 * ((loopInv v1) * (v0 * (v1 * v1)))) :=
  (s379 q v0 v1).trans (congrArg (fun slot : L => (v1 * ((loopInv v1) * slot))) (rightAlt q v0 v1))

private theorem s381 (v0 v1 : L) :
    (((q.c * v0) * v1) * ((loopInv q.c) * v1)) = (v0 * (v1 * v1)) :=
  (s380 q v0 v1).trans (mul_loopInv_cancel_left v1 (v0 * (v1 * v1)))

private theorem s382 (v100 v102 : L) :
    ((v100 * (loopInv v102)) * ((v102 * v100) * (v100 * (loopInv v102)))) = (v100 * ((1 : L) *
      (v100 * (v100 * (loopInv v102))))) :=
  ((s97 q v100 (loopInv v102) v102).symm).trans (congrArg (fun slot : L => (v100 * (slot * (v100
      * (v100 * (loopInv v102)))))) (s5 q v102))

private theorem s383 (v0 v1 : L) :
    ((v0 * (loopInv v1)) * (v1 * (v0 * (v0 * (loopInv v1))))) = (v0 * ((1 : L) * (v0 * (v0 *
      (loopInv v1))))) :=
  (congrArg (fun slot : L => ((v0 * (loopInv v1)) * slot)) (s209 q v1 v0)).symm.trans (s382 q v0 v1)

private theorem s384 (v0 v1 : L) :
    ((v0 * (loopInv v1)) * (v1 * (v0 * (v0 * (loopInv v1))))) = (v0 * (v0 * (v0 * (loopInv v1)))) :=
  (s383 q v0 v1).trans (congrArg (fun slot : L => (v0 * slot)) (Loop.one_mul (v0 * (v0 * (loopInv
      v1)))))

private theorem s385 :
    ((loopInv q.a) * ((q.c * q.a) * q.b)) = ((q.b * q.a) * (q.c * (loopInv q.a))) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) ((s362 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.a ((q.b * q.a) * (q.c * (loopInv q.a))))

private theorem s386 :
    (q.a * (q.c * ((loopInv q.a) * q.b))) = ((q.b * q.a) * (q.c * (loopInv q.a))) :=
  ((s367 q q.a q.b).symm).symm.trans (s385 q)

private theorem s387 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * (loopInv ((loopInv q.c) * v1))) = ((v0 * q.c) * v1) :=
  (congrArg (fun slot : L => (slot * (loopInv ((loopInv q.c) * v1)))) (s371 q v0 v1)).symm.trans
      (mul_loopInv_cancel_right ((v0 * q.c) * v1) ((loopInv q.c) * v1))

private theorem s388 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * ((loopInv v1) * (loopInv (loopInv q.c)))) = ((v0 * q.c) * v1) :=
  (congrArg (fun slot : L => ((v0 * (v1 * v1)) * slot)) (loopInv_mul_rev (loopInv q.c)
      v1)).symm.trans (s387 q v0 v1)

private theorem s389 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * ((loopInv v1) * q.c)) = ((v0 * q.c) * v1) :=
  (congrArg (fun slot : L => ((v0 * (v1 * v1)) * ((loopInv v1) * slot))) (loopInv_loopInv
      q.c)).symm.trans (s388 q v0 v1)

private theorem s390 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * (q.c * (loopInv v1))) = ((v0 * q.c) * v1) :=
  (congrArg (fun slot : L => ((v0 * (v1 * v1)) * slot)) (q.comm (loopInv v1)).symm).symm.trans
      (s389 q v0 v1)

private theorem s391 (v1 v101 : L) :
    ((q.c * (v1 * q.c)) * ((loopInv q.c) * v101)) = ((v1 * (q.c * (loopInv v101))) * (v101 *
      v101)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * v101))) (s73 q q.c v1 v101)).symm.trans
      (s381 q (v1 * (q.c * (loopInv v101))) v101)

private theorem s392 (v0 v1 : L) :
    (q.c * (v0 * (q.c * ((loopInv q.c) * v1)))) = ((v0 * (q.c * (loopInv v1))) * (v1 * v1)) :=
  (s3 q q.c v0 ((loopInv q.c) * v1)).symm.trans (s391 q v0 v1)

private theorem s393 (v0 v1 : L) :
    (q.c * (v0 * v1)) = ((v0 * (q.c * (loopInv v1))) * (v1 * v1)) :=
  (congrArg (fun slot : L => (q.c * (v0 * slot))) (mul_loopInv_cancel_left q.c v1)).symm.trans
      (s392 q v0 v1)

private theorem s394 (v0 v1 : L) :
    ((((loopInv q.c) * v0) * (q.c * (loopInv (v1 * (loopInv q.c))))) * ((v1 * (loopInv q.c)) *
      (v1 * (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  ((s393 q ((loopInv q.c) * v0) (v1 * (loopInv q.c))).symm).trans ((s91 q v0 v1 q.c).symm).symm

private theorem s395 (v0 v1 : L) :
    ((((loopInv q.c) * v0) * (q.c * ((loopInv (loopInv q.c)) * (loopInv v1)))) * ((v1 * (loopInv
      q.c)) * (v1 * (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((((loopInv q.c) * v0) * (q.c * slot)) * ((v1 * (loopInv q.c)) * (v1
      * (loopInv q.c))))) (loopInv_mul_rev v1 (loopInv q.c))).symm.trans (s394 q v0 v1)

private theorem s396 (v0 v1 : L) :
    ((((loopInv q.c) * v0) * (q.c * (q.c * (loopInv v1)))) * ((v1 * (loopInv q.c)) * (v1 *
      (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((((loopInv q.c) * v0) * (q.c * (slot * (loopInv v1)))) * ((v1 *
      (loopInv q.c)) * (v1 * (loopInv q.c))))) (loopInv_loopInv q.c)).symm.trans (s395 q v0 v1)

private theorem s397 (v0 v1 : L) :
    (((loopInv q.c) * ((q.c * v0) * ((loopInv q.c) * (q.c * (q.c * (loopInv v1)))))) * ((v1 *
      (loopInv q.c)) * (v1 * (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  (congrArg (fun slot : L => (slot * ((v1 * (loopInv q.c)) * (v1 * (loopInv q.c))))) (s128 q v0
      (q.c * (q.c * (loopInv v1))))).symm.trans (s396 q v0 v1)

private theorem s398 (v0 v1 : L) :
    (((loopInv q.c) * ((q.c * v0) * (q.c * (loopInv v1)))) * ((v1 * (loopInv q.c)) * (v1 *
      (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  (congrArg (fun slot : L => (((loopInv q.c) * ((q.c * v0) * slot)) * ((v1 * (loopInv q.c)) * (v1
      * (loopInv q.c))))) (loopInv_mul_cancel_left q.c (q.c * (loopInv v1)))).symm.trans (s397 q
      v0 v1)

private theorem s399 (v0 v1 : L) :
    (((loopInv q.c) * (q.c * (q.c * (v0 * (loopInv v1))))) * ((v1 * (loopInv q.c)) * (v1 *
      (loopInv q.c)))) = ((v0 * v1) * (loopInv q.c)) :=
  (congrArg (fun slot : L => (((loopInv q.c) * slot) * ((v1 * (loopInv q.c)) * (v1 * (loopInv
      q.c))))) ((s1 q v0 (loopInv v1)).symm)).symm.trans (s398 q v0 v1)

private theorem s400 (v0 v1 : L) :
    ((q.c * (v0 * (loopInv v1))) * ((v1 * (loopInv q.c)) * (v1 * (loopInv q.c)))) = ((v0 * v1) *
      (loopInv q.c)) :=
  (congrArg (fun slot : L => (slot * ((v1 * (loopInv q.c)) * (v1 * (loopInv q.c)))))
      (loopInv_mul_cancel_left q.c (q.c * (v0 * (loopInv v1))))).symm.trans (s399 q v0 v1)

private theorem s401 (v0 v1 : L) :
    ((q.c * (v0 * (loopInv v1))) * (v1 * ((loopInv q.c) * (v1 * (loopInv q.c))))) = ((v0 * v1) *
      (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.c * (v0 * (loopInv v1))) * slot)) ((s168 q v1 (loopInv
      q.c)).symm)).symm.trans (s400 q v0 v1)

private theorem s402 (v0 v101 v102 : L) :
    ((v0 * (v0 * (v101 * v102))) * (loopInv v101)) = (((v0 * v0) * v101) * (v102 * (loopInv
      v101))) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (leftAlt q v0 (v101 * v102))).symm.trans
      (s175 q v102 (v0 * v0) v101)

private theorem s403 (v0 v1 v2 : L) :
    ((v0 * (v0 * (v1 * v2))) * (loopInv v1)) = ((v0 * (v0 * v1)) * (v2 * (loopInv v1))) :=
  (s402 q v0 v1 v2).trans (congrArg (fun slot : L => (slot * (v2 * (loopInv v1)))) (leftAlt q v0
      v1))

private theorem s404 (v0 v1 v101 v102 : L) :
    ((v0 * (v1 * (v0 * (v101 * v102)))) * (loopInv v101)) = (((v0 * (v1 * v0)) * v101) * (v102 *
      (loopInv v101))) :=
  (congrArg (fun slot : L => (slot * (loopInv v101))) (s3 q v0 v1 (v101 * v102))).symm.trans
      (s175 q v102 (v0 * (v1 * v0)) v101)

private theorem s405 (v0 v1 v2 v3 : L) :
    ((v0 * (v1 * (v0 * (v2 * v3)))) * (loopInv v2)) = ((v0 * (v1 * (v0 * v2))) * (v3 * (loopInv
      v2))) :=
  (s404 q v0 v1 v2 v3).trans (congrArg (fun slot : L => (slot * (v3 * (loopInv v2)))) (s3 q v0 v1
      v2))

private theorem s406 (v1 v2 v100 v101 : L) :
    ((v100 * ((v101 * v1) * v2)) * (loopInv v101)) = ((v100 * v101) * (((v1 * (loopInv v101)) *
      (v101 * v2)) * (loopInv v101))) :=
  (congrArg (fun slot : L => ((v100 * slot) * (loopInv v101))) (s74 q v1 v101
      v2).symm).symm.trans (s175 q ((v1 * (loopInv v101)) * (v101 * v2)) v100 v101)

private theorem s407 (v0 v1 v2 v3 : L) :
    ((v0 * ((v1 * v2) * v3)) * (loopInv v1)) = ((v0 * v1) * (((v2 * (loopInv v1)) * v1) * (v3 *
      (loopInv v1)))) :=
  (s406 q v2 v3 v0 v1).trans (congrArg (fun slot : L => ((v0 * v1) * slot)) (s175 q v3 (v2 *
      (loopInv v1)) v1))

private theorem s408 (v0 v1 v2 v3 : L) :
    ((v0 * ((v1 * v2) * v3)) * (loopInv v1)) = ((v0 * v1) * (v2 * (v3 * (loopInv v1)))) :=
  (s407 q v0 v1 v2 v3).trans (congrArg (fun slot : L => ((v0 * v1) * (slot * (v3 * (loopInv
      v1))))) (loopInv_mul_cancel_right v2 v1))

private theorem s409 (v0 v1 v2 : L) :
    (((v1 * v2) * v0) * (loopInv (v0 * v1))) = (((loopInv v0) * (v0 * v1)) * ((v2 * v0) *
      (loopInv (v0 * v1)))) :=
  (congrArg (fun slot : L => (slot * (loopInv (v0 * v1)))) (s87 q v1 v2 v0)).symm.trans (s175 q
      (v2 * v0) (loopInv v0) (v0 * v1))

private theorem s410 (v0 v1 v2 : L) :
    (((v0 * v1) * v2) * ((loopInv v0) * (loopInv v2))) = (((loopInv v2) * (v2 * v0)) * ((v1 * v2)
      * (loopInv (v2 * v0)))) :=
  (congrArg (fun slot : L => (((v0 * v1) * v2) * slot)) (loopInv_mul_rev v2 v0)).symm.trans (s409
      q v2 v0 v1)

private theorem s411 (v0 v1 v2 : L) :
    (((v0 * v1) * v2) * ((loopInv v0) * (loopInv v2))) = (v0 * ((v1 * v2) * (loopInv (v2 * v0)))) :=
  (s410 q v0 v1 v2).trans (congrArg (fun slot : L => (slot * ((v1 * v2) * (loopInv (v2 * v0)))))
      (loopInv_mul_cancel_left v2 v0))

private theorem s412 (v0 v1 v2 : L) :
    (((v0 * v1) * v2) * ((loopInv v0) * (loopInv v2))) = (v0 * ((v1 * v2) * ((loopInv v0) *
      (loopInv v2)))) :=
  (s411 q v0 v1 v2).trans (congrArg (fun slot : L => (v0 * ((v1 * v2) * slot))) (loopInv_mul_rev
      v2 v0))

private theorem s413 (v100 v101 : L) :
    ((v100 * v101) * ((v101 * v100) * (loopInv v101))) = (v100 * (v101 * (v101 * (v100 * (loopInv
      v101))))) :=
  (s175 q (v101 * v100) v100 v101).symm.trans (s78 q v100 v101 (loopInv v101))

private theorem s414 (v0 v1 : L) :
    ((v0 * v1) * (v1 * (v0 * (loopInv v1)))) = (v0 * (v1 * (v1 * (v0 * (loopInv v1))))) :=
  (congrArg (fun slot : L => ((v0 * v1) * slot)) ((s160 q v1 v0).symm)).symm.trans (s413 q v0 v1)

private theorem s415 (v0 v1 v100 : L) :
    (((v0 * v1) * (loopInv v100)) * (loopInv ((loopInv v100) * v0))) = ((v100 * ((loopInv v100) *
      v0)) * ((v1 * (loopInv v100)) * (loopInv ((loopInv v100) * v0)))) :=
  (congrArg (fun slot : L => (slot * (loopInv ((loopInv v100) * v0)))) ((s91 q v0 v1
      v100).symm).symm).symm.trans (s175 q (v1 * (loopInv v100)) v100 ((loopInv v100) * v0))

private theorem s416 (v0 v1 v2 : L) :
    (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * (loopInv (loopInv v2)))) = ((v2 * ((loopInv v2)
      * v0)) * ((v1 * (loopInv v2)) * (loopInv ((loopInv v2) * v0)))) :=
  (congrArg (fun slot : L => (((v0 * v1) * (loopInv v2)) * slot)) (loopInv_mul_rev (loopInv v2)
      v0)).symm.trans (s415 q v0 v1 v2)

private theorem s417 (v0 v1 v2 : L) :
    (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * v2)) = ((v2 * ((loopInv v2) * v0)) * ((v1 *
      (loopInv v2)) * (loopInv ((loopInv v2) * v0)))) :=
  (congrArg (fun slot : L => (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * slot)))
      (loopInv_loopInv v2)).symm.trans (s416 q v0 v1 v2)

private theorem s418 (v0 v1 v2 : L) :
    (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * v2)) = (v0 * ((v1 * (loopInv v2)) * (loopInv
      ((loopInv v2) * v0)))) :=
  (s417 q v0 v1 v2).trans (congrArg (fun slot : L => (slot * ((v1 * (loopInv v2)) * (loopInv
      ((loopInv v2) * v0))))) (mul_loopInv_cancel_left v2 v0))

private theorem s419 (v0 v1 v2 : L) :
    (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * v2)) = (v0 * ((v1 * (loopInv v2)) * ((loopInv
      v0) * (loopInv (loopInv v2))))) :=
  (s418 q v0 v1 v2).trans (congrArg (fun slot : L => (v0 * ((v1 * (loopInv v2)) * slot)))
      (loopInv_mul_rev (loopInv v2) v0))

private theorem s420 (v0 v1 v2 : L) :
    (((v0 * v1) * (loopInv v2)) * ((loopInv v0) * v2)) = (v0 * ((v1 * (loopInv v2)) * ((loopInv
      v0) * v2))) :=
  (s419 q v0 v1 v2).trans (congrArg (fun slot : L => (v0 * ((v1 * (loopInv v2)) * ((loopInv v0) *
      slot)))) (loopInv_loopInv v2))

private theorem s421 (v1 v100 v101 : L) :
    ((v100 * ((q.c * v101) * v1)) * (loopInv v101)) = ((v100 * v101) * (((v1 * v101) * (q.c *
      (loopInv v101))) * (loopInv v101))) :=
  (congrArg (fun slot : L => ((v100 * slot) * (loopInv v101))) (s287 q v101 v1).symm).symm.trans
      (s175 q ((v1 * v101) * (q.c * (loopInv v101))) v100 v101)

private theorem s422 (v0 v1 v2 : L) :
    ((v0 * ((q.c * v1) * v2)) * (loopInv v1)) = ((v0 * v1) * (((v2 * v1) * v1) * ((loopInv v1) *
      (q.c * ((loopInv v1) * (loopInv v1)))))) :=
  (s421 q v2 v0 v1).trans (congrArg (fun slot : L => ((v0 * v1) * slot)) (s192 q q.c (v2 * v1) v1))

private theorem s423 (v0 v1 v2 : L) :
    ((v0 * ((q.c * v1) * v2)) * (loopInv v1)) = ((v0 * v1) * ((v2 * (v1 * v1)) * ((loopInv v1) *
      (q.c * ((loopInv v1) * (loopInv v1)))))) :=
  (s422 q v0 v1 v2).trans (congrArg (fun slot : L => ((v0 * v1) * (slot * ((loopInv v1) * (q.c *
      ((loopInv v1) * (loopInv v1))))))) (rightAlt q v2 v1))

private theorem s424 (v0 v1 v2 : L) :
    ((v0 * ((q.c * v1) * v2)) * (loopInv v1)) = ((v0 * v1) * ((v2 * (v1 * v1)) * (q.c * ((loopInv
      v1) * ((loopInv v1) * (loopInv v1)))))) :=
  (s423 q v0 v1 v2).trans (congrArg (fun slot : L => ((v0 * v1) * ((v2 * (v1 * v1)) * slot)))
      ((s240 q v1).symm))

private theorem s425 (v0 v1 v2 : L) :
    ((v0 * ((q.c * v1) * v2)) * (loopInv v1)) = ((v0 * v1) * (q.c * (v2 * (loopInv v1)))) :=
  (s424 q v0 v1 v2).trans (congrArg (fun slot : L => ((v0 * v1) * slot)) (s347 q v2 v1))

private theorem s426 (v1 v100 : L) :
    ((loopInv v100) * (q.c * (q.c * (v100 * v1)))) = (((loopInv v100) * q.c) * (v100 * (q.c *
      v1))) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) ((s1 q v100 v1).symm)).symm.trans ((s178 q
      v100 q.c (q.c * v1)).symm)

private theorem s427 (v0 v1 : L) :
    ((loopInv v0) * (q.c * (q.c * (v0 * v1)))) = ((q.c * (loopInv v0)) * (v0 * (q.c * v1))) :=
  (s426 q v1 v0).trans (congrArg (fun slot : L => (slot * (v0 * (q.c * v1)))) (q.comm (loopInv
      v0)).symm)

private theorem s428 (v0 v1 : L) :
    ((loopInv v0) * (q.c * (q.c * (v0 * v1)))) = (v0 * (q.c * ((loopInv v0) * ((loopInv v0) * (v0
      * (q.c * v1)))))) :=
  (s427 q v0 v1).trans (s306 q v0 (v0 * (q.c * v1)))

private theorem s429 (v0 v1 : L) :
    ((loopInv v0) * (q.c * (q.c * (v0 * v1)))) = (v0 * (q.c * ((loopInv v0) * (q.c * v1)))) :=
  (s428 q v0 v1).trans (congrArg (fun slot : L => (v0 * (q.c * ((loopInv v0) * slot))))
      (loopInv_mul_cancel_left v0 (q.c * v1)))

private theorem s430 (v0 v2 : L) :
    (q.c * ((loopInv v0) * ((q.c * v0) * v2))) = ((loopInv v0) * (q.c * (q.c * (v0 * v2)))) :=
  (congrArg (fun slot : L => (q.c * slot)) ((s178 q v0 q.c v2).symm).symm).symm.trans (s45 q
      (loopInv v0) (v0 * v2))

private theorem s431 (v0 v1 : L) :
    (q.c * (v0 * (q.c * ((loopInv v0) * v1)))) = ((loopInv v0) * (q.c * (q.c * (v0 * v1)))) :=
  (congrArg (fun slot : L => (q.c * slot)) ((s367 q v0 v1).symm)).symm.trans (s430 q v0 v1)

private theorem s432 (v0 v1 : L) :
    (q.c * (v0 * (q.c * ((loopInv v0) * v1)))) = (v0 * (q.c * ((loopInv v0) * (q.c * v1)))) :=
  (s431 q v0 v1).trans (s429 q v0 v1)

private theorem s433 (v0 v1 v100 : L) :
    ((loopInv v100) * (v0 * (v1 * (v100 * (loopInv v0))))) = (((loopInv v100) * (v0 * v1)) *
      (v100 * (loopInv v0))) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (s191 q v0 v1 v100)).symm.trans ((s178 q
      v100 (v0 * v1) (loopInv v0)).symm)

private theorem s434 :
    ((q.a * q.b) * (q.d * (loopInv q.c))) = ((loopInv q.c) * (((q.c * q.a) * q.b) * (loopInv
      q.c))) :=
  (congrArg (fun slot : L => (slot * (q.d * (loopInv q.c)))) (loopInv_mul_cancel_left q.c (q.a *
      q.b))).symm.trans (s102 q (loopInv q.c))

private theorem s435 :
    ((q.a * q.b) * (q.d * (loopInv q.c))) = ((loopInv q.c) * (q.c * (q.a * (q.b * (loopInv
      q.c))))) :=
  (s434 q).trans (congrArg (fun slot : L => ((loopInv q.c) * slot)) (s191 q q.c q.a q.b))

private theorem s436 :
    ((q.a * q.b) * (q.d * (loopInv q.c))) = (q.a * (q.b * (loopInv q.c))) :=
  (s435 q).trans (loopInv_mul_cancel_left q.c (q.a * (q.b * (loopInv q.c))))

private theorem s437 (v100 v101 : L) :
    ((v100 * (v101 * v101)) * (v101 * (loopInv v100))) = ((v100 * v101) * ((loopInv v100) * (v100
      * (v101 * (v101 * (loopInv v100)))))) :=
  (s68 q v100 v101 (v101 * (loopInv v100))).trans (congrArg (fun slot : L => ((v100 * v101) *
      ((loopInv v100) * slot))) (s209 q v100 v101))

private theorem s438 (v0 v1 : L) :
    ((v0 * (v1 * v1)) * (v1 * (loopInv v0))) = ((v0 * v1) * (v1 * (v1 * (loopInv v0)))) :=
  (s437 q v0 v1).trans (congrArg (fun slot : L => ((v0 * v1) * slot)) (loopInv_mul_cancel_left v0
      (v1 * (v1 * (loopInv v0)))))

private theorem s439 :
    ((q.d * ((q.c * q.a) * q.b)) * (loopInv q.c)) = (q.d * (((q.a * q.b) * q.c) * ((loopInv q.c)
      * q.d))) :=
  (s83 q (loopInv q.c)).trans (congrArg (fun slot : L => (q.d * slot)) (s215 q q.d (q.a * q.b)))

private theorem s440 :
    ((q.d * q.c) * (q.a * (q.b * (loopInv q.c)))) = (q.d * (((q.a * q.b) * q.c) * ((loopInv q.c)
      * q.d))) :=
  (s408 q q.d q.c q.a q.b).symm.trans (s439 q)

private theorem s441 :
    ((q.c * q.d) * (q.a * (q.b * (loopInv q.c)))) = (q.d * (((q.a * q.b) * q.c) * ((loopInv q.c)
      * q.d))) :=
  (congrArg (fun slot : L => (slot * (q.a * (q.b * (loopInv q.c))))) (q.comm
      q.d).symm).symm.trans (s440 q)

private theorem s442 :
    ((q.c * q.d) * (q.a * (q.b * (loopInv q.c)))) = (q.d * ((q.c * (q.a * q.b)) * ((loopInv q.c)
      * q.d))) :=
  (s441 q).trans (congrArg (fun slot : L => (q.d * (slot * ((loopInv q.c) * q.d)))) (q.comm (q.a
      * q.b)).symm)

private theorem s443 :
    ((q.c * q.d) * (q.a * (q.b * (loopInv q.c)))) = (q.d * ((q.c * (q.a * q.b)) * (q.d * (loopInv
      q.c)))) :=
  (s442 q).trans (congrArg (fun slot : L => (q.d * ((q.c * (q.a * q.b)) * slot))) (s105 q q.d))

private theorem s444 (v0 v101 : L) :
    (((v0 * q.c) * ((loopInv q.c) * (loopInv v101))) * v101) = (((q.c * v0) * (loopInv v101)) *
      ((loopInv q.c) * v101)) :=
  (congrArg (fun slot : L => (slot * v101)) (s215 q (loopInv v101) v0)).symm.trans (s174 q (q.c *
      v0) v101 (loopInv q.c))

private theorem s445 (v0 v1 : L) :
    (((v0 * q.c) * (loopInv v1)) * (v1 * (loopInv q.c))) = (((q.c * v0) * (loopInv v1)) *
      ((loopInv q.c) * v1)) :=
  ((s193 q (loopInv q.c) (v0 * q.c) v1).symm).symm.trans (s444 q v0 v1)

private theorem s446 (v0 v1 : L) :
    (((v0 * q.c) * (loopInv v1)) * (v1 * (loopInv q.c))) = (q.c * ((v0 * (loopInv v1)) *
      ((loopInv q.c) * v1))) :=
  (s445 q v0 v1).trans (s420 q q.c v0 v1)

private theorem s447 (v101 : L) :
    ((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) * (q.d * v101)) =
      v101 :=
  (congrArg (fun slot : L => (slot * (q.d * v101))) ((s219 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.d v101)

private theorem s448 (v0 v2 : L) :
    (((loopInv v0) * ((q.c * v0) * v2)) * (loopInv q.c)) = (q.c * ((loopInv v0) * ((v0 * v2) *
      (loopInv q.c)))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) ((s178 q v0 q.c v2).symm).symm).symm.trans
      (s329 q (loopInv v0) (v0 * v2))

private theorem s449 (v0 v1 : L) :
    ((v0 * (q.c * ((loopInv v0) * v1))) * (loopInv q.c)) = (q.c * ((loopInv v0) * ((v0 * v1) *
      (loopInv q.c)))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) ((s367 q v0 v1).symm)).symm.trans (s448 q v0
      v1)

private theorem s450 (v0 v1 : L) :
    ((v0 * q.c) * (((loopInv v0) * v1) * (loopInv q.c))) = (q.c * ((loopInv v0) * ((v0 * v1) *
      (loopInv q.c)))) :=
  (s175 q ((loopInv v0) * v1) v0 q.c).symm.trans (s449 q v0 v1)

private theorem s451 :
    ((loopInv q.a) * (q.a * (q.b * (loopInv q.c)))) = ((q.b * (loopInv q.a)) * (q.a * (q.d *
      (loopInv q.c)))) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s436 q)).symm.trans (s335 q q.b (q.d *
      (loopInv q.c)) q.a)

private theorem s452 :
    (q.b * (loopInv q.c)) = ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c)))) :=
  (loopInv_mul_cancel_left q.a (q.b * (loopInv q.c))).symm.trans (s451 q)

private theorem s453 (v1 v101 : L) :
    (q.c * ((v1 * (loopInv v101)) * ((loopInv q.c) * v101))) = (q.c * ((loopInv v101) * ((v101 *
      v1) * (loopInv q.c)))) :=
  ((s270 q (v1 * (loopInv v101)) v101).symm).trans (congrArg (fun slot : L => (q.c * slot)) (s335
      q v1 (loopInv q.c) v101).symm)

private theorem s454 (v1 v100 : L) :
    ((loopInv v100) * ((v100 * q.c) * (v1 * (loopInv q.c)))) = (((v1 * q.c) * (loopInv v100)) *
      (v100 * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv v100) * slot)) (s326 q v100 v1)).symm.trans (s335 q (v1 *
      q.c) (loopInv q.c) v100)

private theorem s455 (v0 v1 : L) :
    (v0 * (q.c * ((loopInv v0) * (v1 * (loopInv q.c))))) = (((v1 * q.c) * (loopInv v0)) * (v0 *
      (loopInv q.c))) :=
  (s298 q (v1 * (loopInv q.c)) v0).symm.trans (s454 q v1 v0)

private theorem s456 (v0 v1 : L) :
    (v1 * (q.c * ((loopInv v1) * (v0 * (loopInv q.c))))) = (q.c * ((v0 * (loopInv v1)) *
      ((loopInv q.c) * v1))) :=
  ((s455 q v1 v0).symm).symm.trans (s446 q v0 v1)

private theorem s457 (v0 v1 : L) :
    (q.c * ((loopInv v0) * ((v0 * v1) * (loopInv q.c)))) = (v0 * (q.c * ((loopInv v0) * (v1 *
      (loopInv q.c))))) :=
  ((s453 q v1 v0).symm).trans ((s456 q v1 v0).symm)

private theorem s458 (v0 v1 : L) :
    ((v0 * q.c) * (((loopInv v0) * v1) * (loopInv q.c))) = (v0 * (q.c * ((loopInv v0) * (v1 *
      (loopInv q.c))))) :=
  (s450 q v0 v1).trans (s457 q v0 v1)

private theorem s459 :
    ((loopInv (q.b * (loopInv q.a))) * (q.b * (loopInv q.c))) = (q.a * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv (q.b * (loopInv q.a))) * slot)) ((s452
      q).symm)).symm.trans (loopInv_mul_cancel_left (q.b * (loopInv q.a)) (q.a * (q.d * (loopInv
      q.c))))

private theorem s460 :
    (((loopInv (loopInv q.a)) * (loopInv q.b)) * (q.b * (loopInv q.c))) = (q.a * (q.d * (loopInv
      q.c))) :=
  (congrArg (fun slot : L => (slot * (q.b * (loopInv q.c)))) (loopInv_mul_rev q.b (loopInv
      q.a))).symm.trans (s459 q)

private theorem s461 :
    ((q.a * (loopInv q.b)) * (q.b * (loopInv q.c))) = (q.a * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((slot * (loopInv q.b)) * (q.b * (loopInv q.c)))) (loopInv_loopInv
      q.a)).symm.trans (s460 q)

private theorem s462 :
    ((q.b * (loopInv q.c)) * ((loopInv (q.a * (q.d * (loopInv q.c)))) * ((q.b * (loopInv q.a)) *
      (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a *
      (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.a * (q.d * (loopInv q.c)))) * ((q.b * (loopInv
      q.a)) * (q.a * (q.d * (loopInv q.c))))))) ((s452 q).symm)).symm.trans ((s15 q (q.b *
      (loopInv q.a)) (q.a * (q.d * (loopInv q.c)))).symm)

private theorem s463 :
    ((q.b * (loopInv q.c)) * (((loopInv (q.d * (loopInv q.c))) * (loopInv q.a)) * ((q.b *
      (loopInv q.a)) * (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b *
      (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (slot * ((q.b * (loopInv q.a)) * (q.a *
      (q.d * (loopInv q.c))))))) (loopInv_mul_rev q.a (q.d * (loopInv q.c)))).symm.trans (s462 q)

private theorem s464 :
    ((q.b * (loopInv q.c)) * ((((loopInv (loopInv q.c)) * (loopInv q.d)) * (loopInv q.a)) * ((q.b
      * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b *
      (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * ((slot * (loopInv q.a)) * ((q.b * (loopInv
      q.a)) * (q.a * (q.d * (loopInv q.c))))))) (loopInv_mul_rev q.d (loopInv q.c))).symm.trans
      (s463 q)

private theorem s465 :
    ((q.b * (loopInv q.c)) * (((q.c * (loopInv q.d)) * (loopInv q.a)) * ((q.b * (loopInv q.a)) *
      (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a *
      (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (((slot * (loopInv q.d)) * (loopInv q.a)) *
      ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))) (loopInv_loopInv
      q.c)).symm.trans (s464 q)

private theorem s466 :
    ((q.b * (loopInv q.c)) * (((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c *
      (q.a * q.b)))) * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))
      = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (((q.c * slot) * (loopInv q.a)) * ((q.b *
      (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))) ((s219 q).symm)).symm.trans (s465 q)

private theorem s467 :
    ((q.b * (loopInv q.c)) * (((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c *
      q.a))) * (q.b * (loopInv q.a))) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))
      = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (slot * ((q.b * (loopInv q.a)) * (q.a *
      (q.d * (loopInv q.c))))))) (s405 q q.c ((loopInv q.b) * ((loopInv q.c) * (loopInv q.a)))
      q.a q.b)).symm.trans (s466 q)

private theorem s468 :
    ((q.b * (loopInv q.c)) * (((q.c * (loopInv q.b)) * (q.b * (loopInv q.a))) * ((q.b * (loopInv
      q.a)) * (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a))
      * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (((q.c * slot) * (q.b * (loopInv q.a))) *
      ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))) (s142 q (loopInv q.b)
      q.a)).symm.trans (s467 q)

private theorem s469 :
    ((q.b * (loopInv q.c)) * ((q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * (loopInv
      q.a)))))) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv
      q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (slot * ((q.b * (loopInv q.a)) * (q.a *
      (q.d * (loopInv q.c))))))) (s306 q q.b (q.b * (loopInv q.a)))).symm.trans (s468 q)

private theorem s470 :
    ((q.b * (loopInv q.c)) * ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * ((q.b * (loopInv
      q.a)) * (q.a * (q.d * (loopInv q.c)))))) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a))
      * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * ((q.b * (q.c * ((loopInv q.b) * slot))) *
      ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))))) (loopInv_mul_cancel_left q.b
      (loopInv q.a))).symm.trans (s469 q)

private theorem s471 :
    ((q.b * (loopInv q.c)) * ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.b * (loopInv
      q.c)))) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c)))))
      :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * ((q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a)))) * slot))) ((s452 q).symm)).symm.trans (s470 q)

private theorem s472 :
    ((q.b * (loopInv q.c)) * (q.b * (((loopInv q.b) * (loopInv q.a)) * q.b))) = ((q.b * (loopInv
      q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * slot)) (s351 q q.b ((loopInv q.b) *
      (loopInv q.a)))).symm.trans (s471 q)

private theorem s473 :
    ((q.b * (loopInv q.c)) * (q.b * ((loopInv q.b) * ((loopInv q.a) * q.b)))) = ((q.b * (loopInv
      q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * (q.b * slot))) ((s151 q (loopInv q.a)
      q.b).symm)).symm.trans (s472 q)

private theorem s474 :
    ((q.b * (loopInv q.c)) * ((loopInv q.a) * q.b)) = ((q.b * (loopInv q.a)) * ((q.b * (loopInv
      q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.b * (loopInv q.c)) * slot)) (mul_loopInv_cancel_left q.b
      ((loopInv q.a) * q.b))).symm.trans (s473 q)

private theorem s475 :
    (q.c * (q.b * ((loopInv q.c) * ((loopInv q.c) * ((loopInv q.a) * q.b))))) = ((q.b * (loopInv
      q.a)) * ((q.b * (loopInv q.a)) * (q.a * (q.d * (loopInv q.c))))) :=
  ((s181 q q.b ((loopInv q.a) * q.b)).symm).symm.trans (s474 q)

private theorem s476 :
    (q.c * (q.b * ((loopInv q.c) * ((loopInv q.c) * ((loopInv q.a) * q.b))))) = ((q.b * (loopInv
      q.a)) * (q.b * (loopInv q.c))) :=
  (s475 q).trans (congrArg (fun slot : L => ((q.b * (loopInv q.a)) * slot)) ((s452 q).symm))

private theorem s477 :
    ((q.a * (q.d * (loopInv q.c))) * (loopInv (q.b * (loopInv q.c)))) = (q.a * (loopInv q.b)) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.b * (loopInv q.c))))) (s461 q)).symm.trans
      (mul_loopInv_cancel_right (q.a * (loopInv q.b)) (q.b * (loopInv q.c)))

private theorem s478 :
    ((q.a * (q.d * (loopInv q.c))) * ((loopInv (loopInv q.c)) * (loopInv q.b))) = (q.a * (loopInv
      q.b)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * slot)) (loopInv_mul_rev q.b
      (loopInv q.c))).symm.trans (s477 q)

private theorem s479 :
    ((q.a * (q.d * (loopInv q.c))) * (q.c * (loopInv q.b))) = (q.a * (loopInv q.b)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * (slot * (loopInv q.b))))
      (loopInv_loopInv q.c)).symm.trans (s478 q)

private theorem s480 :
    ((q.c * (q.a * (loopInv q.b))) * (q.c * (q.b * (loopInv q.c)))) = (q.c * (q.c * (q.a * (q.d *
      (loopInv q.c))))) :=
  ((s1 q (q.a * (loopInv q.b)) (q.b * (loopInv q.c))).symm).trans (congrArg (fun slot : L => (q.c
      * (q.c * slot))) (s461 q))

private theorem s481 :
    ((q.c * (q.a * (loopInv q.b))) * q.b) = (q.c * (q.c * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (loopInv q.b))) * slot)) (s39 q q.b)).symm.trans
      (s480 q)

private theorem s482 :
    ((q.c * (loopInv q.b)) * (q.b * q.a)) = (q.c * (q.c * (q.a * (q.d * (loopInv q.c))))) :=
  ((s193 q q.a q.c q.b).symm).symm.trans (s481 q)

private theorem s483 :
    (q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * q.a))))) = (q.c * (q.c * (q.a * (q.d *
      (loopInv q.c))))) :=
  (s306 q q.b (q.b * q.a)).symm.trans (s482 q)

private theorem s484 :
    (q.b * (q.c * ((loopInv q.b) * q.a))) = (q.c * (q.c * (q.a * (q.d * (loopInv q.c))))) :=
  (congrArg (fun slot : L => (q.b * (q.c * ((loopInv q.b) * slot)))) (loopInv_mul_cancel_left q.b
      q.a)).symm.trans (s483 q)

private theorem s485 :
    ((q.a * (q.d * (loopInv q.c))) * ((loopInv (q.b * (loopInv q.c))) * ((loopInv (q.a * (loopInv
      q.b))) * (q.b * (loopInv q.c))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.b * (loopInv q.c))) * ((loopInv (q.a * (loopInv
      q.b))) * (q.b * (loopInv q.c)))))) (s461 q)).symm.trans (s158 q (q.a * (loopInv q.b)) (q.b
      * (loopInv q.c)))

private theorem s486 :
    ((q.a * (q.d * (loopInv q.c))) * (((loopInv (loopInv q.c)) * (loopInv q.b)) * ((loopInv (q.a
      * (loopInv q.b))) * (q.b * (loopInv q.c))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * (slot * ((loopInv (q.a * (loopInv
      q.b))) * (q.b * (loopInv q.c)))))) (loopInv_mul_rev q.b (loopInv q.c))).symm.trans (s485 q)

private theorem s487 :
    ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * ((loopInv (q.a * (loopInv q.b))) *
      (q.b * (loopInv q.c))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * ((slot * (loopInv q.b)) * ((loopInv
      (q.a * (loopInv q.b))) * (q.b * (loopInv q.c)))))) (loopInv_loopInv q.c)).symm.trans (s486
      q)

private theorem s488 :
    ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * (((loopInv (loopInv q.b)) *
      (loopInv q.a)) * (q.b * (loopInv q.c))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * (slot *
      (q.b * (loopInv q.c)))))) (loopInv_mul_rev q.a (loopInv q.b))).symm.trans (s487 q)

private theorem s489 :
    ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * ((q.b * (loopInv q.a)) * (q.b *
      (loopInv q.c))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * ((slot *
      (loopInv q.a)) * (q.b * (loopInv q.c)))))) (loopInv_loopInv q.b)).symm.trans (s488 q)

private theorem s490 :
    ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * (q.c * (q.b * ((loopInv q.c) *
      ((loopInv q.c) * ((loopInv q.a) * q.b))))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.b)) * slot)))
      ((s476 q).symm)).symm.trans (s489 q)

private theorem s491 :
    ((q.a * (q.d * (loopInv q.c))) * (q.c * (q.c * ((loopInv q.b) * (q.b * ((loopInv q.c) *
      ((loopInv q.c) * ((loopInv q.a) * q.b)))))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * slot)) ((s1 q (loopInv q.b) (q.b *
      ((loopInv q.c) * ((loopInv q.c) * ((loopInv q.a) * q.b))))).symm)).symm.trans (s490 q)

private theorem s492 :
    ((q.a * (q.d * (loopInv q.c))) * (q.c * (q.c * ((loopInv q.c) * ((loopInv q.c) * ((loopInv
      q.a) * q.b)))))) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * (q.c * (q.c * slot))))
      (loopInv_mul_cancel_left q.b ((loopInv q.c) * ((loopInv q.c) * ((loopInv q.a) *
      q.b))))).symm.trans (s491 q)

private theorem s493 :
    ((q.a * (q.d * (loopInv q.c))) * (q.c * ((loopInv q.c) * ((loopInv q.a) * q.b)))) = (q.b *
      (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * (q.c * slot)))
      (mul_loopInv_cancel_left q.c ((loopInv q.c) * ((loopInv q.a) * q.b)))).symm.trans (s492 q)

private theorem s494 :
    ((q.a * (q.d * (loopInv q.c))) * ((loopInv q.a) * q.b)) = (q.b * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * slot)) (mul_loopInv_cancel_left q.c
      ((loopInv q.a) * q.b))).symm.trans (s493 q)

private theorem s495 :
    ((q.b * (q.a * (q.d * (loopInv q.c)))) * (loopInv (loopInv q.c))) = (q.b * ((q.a * (loopInv
      q.b)) * q.b)) :=
  (congrArg (fun slot : L => ((q.b * slot) * (loopInv (loopInv q.c)))) (s461 q)).symm.trans (s71
      q q.b (q.a * (loopInv q.b)) (loopInv q.c))

private theorem s496 :
    ((q.b * (q.a * (q.d * (loopInv q.c)))) * q.c) = (q.b * ((q.a * (loopInv q.b)) * q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.a * (q.d * (loopInv q.c)))) * slot)) (loopInv_loopInv
      q.c)).symm.trans (s495 q)

private theorem s497 :
    (q.c * (q.b * (q.a * (q.d * (loopInv q.c))))) = (q.b * ((q.a * (loopInv q.b)) * q.b)) :=
  (q.comm (q.b * (q.a * (q.d * (loopInv q.c))))).symm.symm.trans (s496 q)

private theorem s498 :
    (q.c * (q.b * (q.a * (q.d * (loopInv q.c))))) = (q.b * q.a) :=
  (s497 q).trans (congrArg (fun slot : L => (q.b * slot)) (loopInv_mul_cancel_right q.a q.b))

private theorem s499 :
    (((loopInv (q.b * (loopInv q.c))) * ((loopInv (loopInv q.b)) * (loopInv q.a))) * (q.a * (q.d
      * (loopInv q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => (((loopInv (q.b * (loopInv q.c))) * ((loopInv (loopInv q.b)) *
      (loopInv q.a))) * slot)) (s461 q)).symm.trans (s147 q q.a (loopInv q.b) (q.b * (loopInv
      q.c)))

private theorem s500 :
    ((((loopInv (loopInv q.c)) * (loopInv q.b)) * ((loopInv (loopInv q.b)) * (loopInv q.a))) *
      (q.a * (q.d * (loopInv q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => ((slot * ((loopInv (loopInv q.b)) * (loopInv q.a))) * (q.a * (q.d *
      (loopInv q.c))))) (loopInv_mul_rev q.b (loopInv q.c))).symm.trans (s499 q)

private theorem s501 :
    (((q.c * (loopInv q.b)) * ((loopInv (loopInv q.b)) * (loopInv q.a))) * (q.a * (q.d * (loopInv
      q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => (((slot * (loopInv q.b)) * ((loopInv (loopInv q.b)) * (loopInv
      q.a))) * (q.a * (q.d * (loopInv q.c))))) (loopInv_loopInv q.c)).symm.trans (s500 q)

private theorem s502 :
    (((q.c * (loopInv q.b)) * (q.b * (loopInv q.a))) * (q.a * (q.d * (loopInv q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => (((q.c * (loopInv q.b)) * (slot * (loopInv q.a))) * (q.a * (q.d *
      (loopInv q.c))))) (loopInv_loopInv q.b)).symm.trans (s501 q)

private theorem s503 :
    ((q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * (loopInv q.a)))))) * (q.a * (q.d *
      (loopInv q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => (slot * (q.a * (q.d * (loopInv q.c))))) (s306 q q.b (q.b * (loopInv
      q.a)))).symm.trans (s502 q)

private theorem s504 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.a * (q.d * (loopInv q.c)))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.b * (q.c * ((loopInv q.b) * slot))) * (q.a * (q.d * (loopInv
      q.c))))) (loopInv_mul_cancel_left q.b (loopInv q.a))).symm.trans (s503 q)

private theorem s505 :
    ((q.c * (q.a * (loopInv q.b))) * ((q.b * (loopInv q.c)) * (q.b * (loopInv q.c)))) = ((q.a *
      (q.d * (loopInv q.c))) * (q.c * (q.b * (loopInv q.c)))) :=
  ((s377 q (q.a * (loopInv q.b)) (q.b * (loopInv q.c))).symm).trans (congrArg (fun slot : L =>
      (slot * (q.c * (q.b * (loopInv q.c))))) (s461 q))

private theorem s506 :
    ((q.c * (q.a * (loopInv q.b))) * (q.b * ((loopInv q.c) * (q.b * (loopInv q.c))))) = ((q.a *
      (q.d * (loopInv q.c))) * (q.c * (q.b * (loopInv q.c)))) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (loopInv q.b))) * slot)) ((s168 q q.b (loopInv
      q.c)).symm)).symm.trans (s505 q)

private theorem s507 :
    ((q.a * q.b) * (loopInv q.c)) = ((q.a * (q.d * (loopInv q.c))) * (q.c * (q.b * (loopInv
      q.c)))) :=
  (s401 q q.a q.b).symm.trans (s506 q)

private theorem s508 :
    ((q.a * q.b) * (loopInv q.c)) = ((q.a * (q.d * (loopInv q.c))) * q.b) :=
  (s507 q).trans (congrArg (fun slot : L => ((q.a * (q.d * (loopInv q.c))) * slot)) (s39 q q.b))

private theorem s509 :
    ((loopInv q.b) * (q.b * q.a)) = ((q.b * q.c) * ((loopInv q.b) * (q.a * (q.d * (loopInv
      q.c))))) :=
  (congrArg (fun slot : L => ((loopInv q.b) * slot)) (s498 q)).symm.trans ((s304 q q.b (q.a *
      (q.d * (loopInv q.c)))).symm)

private theorem s510 :
    q.a = ((q.b * q.c) * ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))) :=
  (loopInv_mul_cancel_left q.b q.a).symm.trans (s509 q)

private theorem s511 :
    q.a = ((q.c * q.b) * ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))) :=
  (s510 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.b) * (q.a * (q.d * (loopInv
      q.c)))))) (q.comm q.b).symm)

private theorem s512 :
    (((q.a * (q.d * (loopInv q.c))) * q.c) * q.b) = (q.b * (q.c * ((loopInv q.b) * ((q.a * q.b) *
      (loopInv q.c))))) :=
  ((s305 q q.b (q.a * (q.d * (loopInv q.c)))).symm).trans (congrArg (fun slot : L => (q.b * (q.c
      * ((loopInv q.b) * slot)))) ((s508 q).symm))

private theorem s513 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * q.b) = (q.b * (q.c * ((loopInv q.b) * ((q.a * q.b) *
      (loopInv q.c))))) :=
  (congrArg (fun slot : L => (slot * q.b)) (q.comm (q.a * (q.d * (loopInv
      q.c)))).symm).symm.trans (s512 q)

private theorem s514 :
    ((q.c * (q.b * q.b)) * ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))) = ((q.c * q.b) *
      ((loopInv q.c) * q.a)) :=
  (s68 q q.c q.b ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))).trans (congrArg (fun slot : L
      => ((q.c * q.b) * ((loopInv q.c) * slot))) ((s511 q).symm))

private theorem s515 :
    (q.b * (q.c * (q.b * ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))))) = ((q.c * q.b) *
      ((loopInv q.c) * q.a)) :=
  (s141 q q.b ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))).symm.trans (s514 q)

private theorem s516 :
    (q.b * (q.c * (q.a * (q.d * (loopInv q.c))))) = ((q.c * q.b) * ((loopInv q.c) * q.a)) :=
  (congrArg (fun slot : L => (q.b * (q.c * slot))) (mul_loopInv_cancel_left q.b (q.a * (q.d *
      (loopInv q.c))))).symm.trans (s515 q)

private theorem s517 :
    (q.b * (q.c * (q.a * (q.d * (loopInv q.c))))) = ((q.c * q.b) * (q.a * (loopInv q.c))) :=
  (s516 q).trans (congrArg (fun slot : L => ((q.c * q.b) * slot)) (s105 q q.a))

private theorem s518 :
    (((q.c * q.a) * ((q.d * (loopInv q.c)) * q.c)) * (loopInv q.b)) = (q.c * (q.a * (loopInv
      q.b))) :=
  (s103 q q.a (q.d * (loopInv q.c)) q.c (loopInv q.b)).trans (congrArg (fun slot : L => (q.c *
      slot)) (s479 q))

private theorem s519 :
    (((q.c * q.a) * (q.c * (q.d * (loopInv q.c)))) * (loopInv q.b)) = (q.c * (q.a * (loopInv
      q.b))) :=
  (congrArg (fun slot : L => (((q.c * q.a) * slot) * (loopInv q.b))) (q.comm (q.d * (loopInv
      q.c))).symm).symm.trans (s518 q)

private theorem s520 :
    (((q.c * q.a) * q.d) * (loopInv q.b)) = (q.c * (q.a * (loopInv q.b))) :=
  (congrArg (fun slot : L => (((q.c * q.a) * slot) * (loopInv q.b))) (s39 q q.d)).symm.trans
      (s519 q)

private theorem s521 :
    ((q.c * (q.a * (loopInv q.b))) * (loopInv (loopInv q.b))) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => (slot * (loopInv (loopInv q.b)))) (s520 q)).symm.trans
      (mul_loopInv_cancel_right ((q.c * q.a) * q.d) (loopInv q.b))

private theorem s522 :
    ((q.c * (q.a * (loopInv q.b))) * q.b) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (loopInv q.b))) * slot)) (loopInv_loopInv
      q.b)).symm.trans (s521 q)

private theorem s523 :
    ((q.c * (loopInv q.b)) * (q.b * q.a)) = ((q.c * q.a) * q.d) :=
  ((s193 q q.a q.c q.b).symm).symm.trans (s522 q)

private theorem s524 :
    (q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * q.a))))) = ((q.c * q.a) * q.d) :=
  (s306 q q.b (q.b * q.a)).symm.trans (s523 q)

private theorem s525 :
    (q.b * (q.c * ((loopInv q.b) * q.a))) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => (q.b * (q.c * ((loopInv q.b) * slot)))) (loopInv_mul_cancel_left q.b
      q.a)).symm.trans (s524 q)

private theorem s526 :
    (q.c * (q.c * (q.a * (q.d * (loopInv q.c))))) = ((q.c * q.a) * q.d) :=
  (s484 q).symm.trans (s525 q)

private theorem s527 :
    ((loopInv q.b) * ((q.c * q.a) * q.d)) = (q.c * ((loopInv q.b) * q.a)) :=
  (congrArg (fun slot : L => ((loopInv q.b) * slot)) (s525 q)).symm.trans
      (loopInv_mul_cancel_left q.b (q.c * ((loopInv q.b) * q.a)))

private theorem s528 :
    ((q.b * ((q.c * q.a) * q.d)) * ((loopInv ((loopInv q.b) * q.a)) * (loopInv q.b))) = (q.b *
      q.c) :=
  (congrArg (fun slot : L => ((q.b * slot) * ((loopInv ((loopInv q.b) * q.a)) * (loopInv q.b))))
      (s525 q)).symm.trans (s58 q q.b ((loopInv q.b) * q.a))

private theorem s529 :
    ((q.b * ((q.c * q.a) * q.d)) * (((loopInv q.a) * (loopInv (loopInv q.b))) * (loopInv q.b))) =
      (q.b * q.c) :=
  (congrArg (fun slot : L => ((q.b * ((q.c * q.a) * q.d)) * (slot * (loopInv q.b))))
      (loopInv_mul_rev (loopInv q.b) q.a)).symm.trans (s528 q)

private theorem s530 :
    ((q.b * ((q.c * q.a) * q.d)) * (((loopInv q.a) * q.b) * (loopInv q.b))) = (q.b * q.c) :=
  (congrArg (fun slot : L => ((q.b * ((q.c * q.a) * q.d)) * (((loopInv q.a) * slot) * (loopInv
      q.b)))) (loopInv_loopInv q.b)).symm.trans (s529 q)

private theorem s531 :
    ((q.b * ((q.c * q.a) * q.d)) * (loopInv q.a)) = (q.b * q.c) :=
  (congrArg (fun slot : L => ((q.b * ((q.c * q.a) * q.d)) * slot)) (mul_loopInv_cancel_right
      (loopInv q.a) q.b)).symm.trans (s530 q)

private theorem s532 :
    ((q.b * q.a) * (q.c * (q.d * (loopInv q.a)))) = (q.b * q.c) :=
  (s425 q q.b q.a q.d).symm.trans (s531 q)

private theorem s533 :
    ((q.b * q.a) * (q.c * (q.d * (loopInv q.a)))) = (q.c * q.b) :=
  (s532 q).trans (q.comm q.b).symm

private theorem s534 :
    (((q.c * q.a) * q.d) * ((loopInv q.c) * q.b)) = (q.b * (((loopInv q.b) * q.a) * q.b)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * q.b))) (s525 q)).symm.trans (s129 q
      ((loopInv q.b) * q.a) q.b)

private theorem s535 :
    (((q.c * q.a) * q.d) * (q.b * (loopInv q.c))) = (q.b * (((loopInv q.b) * q.a) * q.b)) :=
  (congrArg (fun slot : L => (((q.c * q.a) * q.d) * slot)) (s105 q q.b)).symm.trans (s534 q)

private theorem s536 :
    (((q.c * q.a) * q.d) * (q.b * (loopInv q.c))) = (q.b * ((loopInv q.b) * (q.a * q.b))) :=
  (s535 q).trans (congrArg (fun slot : L => (q.b * slot)) ((s151 q q.a q.b).symm))

private theorem s537 :
    (((q.c * q.a) * q.d) * (q.b * (loopInv q.c))) = (q.a * q.b) :=
  (s536 q).trans (mul_loopInv_cancel_left q.b (q.a * q.b))

private theorem s538 :
    (q.b * (q.c * ((loopInv q.b) * q.a))) = (q.a * ((q.d * q.a) * (q.c * (loopInv q.a)))) :=
  (s525 q).trans (s287 q q.a q.d)

private theorem s539 :
    ((q.c * q.a) * q.d) = (q.a * ((q.d * q.a) * (q.c * (loopInv q.a)))) :=
  (s525 q).symm.trans (s538 q)

private theorem s540 :
    ((loopInv (q.b * q.a)) * (q.c * q.b)) = (q.c * (q.d * (loopInv q.a))) :=
  (congrArg (fun slot : L => ((loopInv (q.b * q.a)) * slot)) (s533 q)).symm.trans
      (loopInv_mul_cancel_left (q.b * q.a) (q.c * (q.d * (loopInv q.a))))

private theorem s541 :
    (((loopInv q.a) * (loopInv q.b)) * (q.c * q.b)) = (q.c * (q.d * (loopInv q.a))) :=
  (congrArg (fun slot : L => (slot * (q.c * q.b))) (loopInv_mul_rev q.b q.a)).symm.trans (s540 q)

private theorem s542 :
    ((q.b * q.c) * ((loopInv q.b) * (loopInv q.a))) = (q.c * (q.d * (loopInv q.a))) :=
  (s357 q (loopInv q.a) q.b).symm.trans (s541 q)

private theorem s543 :
    ((q.c * q.b) * ((loopInv q.b) * (loopInv q.a))) = (q.c * (q.d * (loopInv q.a))) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.b) * (loopInv q.a)))) (q.comm
      q.b).symm).symm.trans (s542 q)

private theorem s544 :
    ((q.a * q.b) * (loopInv (q.b * (loopInv q.c)))) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.b * (loopInv q.c))))) (s537 q)).symm.trans
      (mul_loopInv_cancel_right ((q.c * q.a) * q.d) (q.b * (loopInv q.c)))

private theorem s545 :
    ((q.a * q.b) * ((loopInv (loopInv q.c)) * (loopInv q.b))) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => ((q.a * q.b) * slot)) (loopInv_mul_rev q.b (loopInv
      q.c))).symm.trans (s544 q)

private theorem s546 :
    ((q.a * q.b) * (q.c * (loopInv q.b))) = ((q.c * q.a) * q.d) :=
  (congrArg (fun slot : L => ((q.a * q.b) * (slot * (loopInv q.b)))) (loopInv_loopInv
      q.c)).symm.trans (s545 q)

private theorem s547 :
    (((loopInv (q.b * (loopInv q.c))) * ((q.c * q.a) * q.d)) * (q.b * (loopInv q.c))) = ((loopInv
      (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  ((s151 q ((q.c * q.a) * q.d) (q.b * (loopInv q.c))).symm).trans (congrArg (fun slot : L =>
      ((loopInv (q.b * (loopInv q.c))) * slot)) (s537 q))

private theorem s548 :
    ((((loopInv (loopInv q.c)) * (loopInv q.b)) * ((q.c * q.a) * q.d)) * (q.b * (loopInv q.c))) =
      ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => ((slot * ((q.c * q.a) * q.d)) * (q.b * (loopInv q.c))))
      (loopInv_mul_rev q.b (loopInv q.c))).symm.trans (s547 q)

private theorem s549 :
    (((q.c * (loopInv q.b)) * ((q.c * q.a) * q.d)) * (q.b * (loopInv q.c))) = ((loopInv (q.b *
      (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => (((slot * (loopInv q.b)) * ((q.c * q.a) * q.d)) * (q.b * (loopInv
      q.c)))) (loopInv_loopInv q.c)).symm.trans (s548 q)

private theorem s550 :
    ((q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * ((q.c * q.a) * q.d))))) * (q.b * (loopInv
      q.c))) = ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => (slot * (q.b * (loopInv q.c)))) (s306 q q.b ((q.c * q.a) *
      q.d))).symm.trans (s549 q)

private theorem s551 :
    ((q.b * (q.c * ((loopInv q.b) * (q.c * ((loopInv q.b) * q.a))))) * (q.b * (loopInv q.c))) =
      ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.c * ((loopInv q.b) * slot))) * (q.b * (loopInv q.c))))
      (s527 q)).symm.trans (s550 q)

private theorem s552 :
    ((q.c * (q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * q.a))))) * (q.b * (loopInv q.c))) =
      ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => (slot * (q.b * (loopInv q.c)))) ((s432 q q.b ((loopInv q.b) *
      q.a)).symm)).symm.trans (s551 q)

private theorem s553 :
    (((loopInv q.b) * (q.c * (q.c * q.a))) * (q.b * (loopInv q.c))) = ((loopInv (q.b * (loopInv
      q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => (slot * (q.b * (loopInv q.c)))) (s307 q q.b q.a)).symm.trans (s552 q)

private theorem s554 :
    ((loopInv q.b) * (q.c * ((q.c * q.a) * (q.b * (loopInv q.c))))) = ((loopInv (q.b * (loopInv
      q.c))) * (q.a * q.b)) :=
  ((s433 q q.c (q.c * q.a) q.b).symm).symm.trans (s553 q)

private theorem s555 :
    ((loopInv q.b) * (q.a * (q.c * (q.c * (q.b * (loopInv q.c)))))) = ((loopInv (q.b * (loopInv
      q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => ((loopInv q.b) * slot)) ((s255 q q.a (q.b * (loopInv
      q.c))).symm)).symm.trans (s554 q)

private theorem s556 :
    ((loopInv q.b) * (q.a * (q.c * q.b))) = ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)) :=
  (congrArg (fun slot : L => ((loopInv q.b) * (q.a * (q.c * slot)))) (s39 q q.b)).symm.trans
      (s555 q)

private theorem s557 :
    ((loopInv q.b) * (q.a * (q.c * q.b))) = (((loopInv (loopInv q.c)) * (loopInv q.b)) * (q.a *
      q.b)) :=
  (s556 q).trans (congrArg (fun slot : L => (slot * (q.a * q.b))) (loopInv_mul_rev q.b (loopInv
      q.c)))

private theorem s558 :
    ((loopInv q.b) * (q.a * (q.c * q.b))) = ((q.c * (loopInv q.b)) * (q.a * q.b)) :=
  (s557 q).trans (congrArg (fun slot : L => ((slot * (loopInv q.b)) * (q.a * q.b)))
      (loopInv_loopInv q.c))

private theorem s559 :
    ((loopInv q.b) * (q.a * (q.c * q.b))) = (q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.a
      * q.b))))) :=
  (s558 q).trans (s306 q q.b (q.a * q.b))

private theorem s560 :
    (((q.b * (loopInv q.c)) * q.c) * ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b))) = (((q.c *
      q.a) * q.d) * ((q.b * (loopInv q.c)) * q.c)) :=
  (congrArg (fun slot : L => (((q.b * (loopInv q.c)) * q.c) * ((loopInv (q.b * (loopInv q.c))) *
      slot))) (s537 q)).symm.trans ((s293 q ((q.c * q.a) * q.d) (q.b * (loopInv q.c))).symm)

private theorem s561 :
    ((q.c * (q.b * (loopInv q.c))) * ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b))) = (((q.c *
      q.a) * q.d) * ((q.b * (loopInv q.c)) * q.c)) :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)))) (q.comm
      (q.b * (loopInv q.c))).symm).symm.trans (s560 q)

private theorem s562 :
    (q.b * ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b))) = (((q.c * q.a) * q.d) * ((q.b *
      (loopInv q.c)) * q.c)) :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.b * (loopInv q.c))) * (q.a * q.b)))) (s39 q
      q.b)).symm.trans (s561 q)

private theorem s563 :
    (q.b * (((loopInv (loopInv q.c)) * (loopInv q.b)) * (q.a * q.b))) = (((q.c * q.a) * q.d) *
      ((q.b * (loopInv q.c)) * q.c)) :=
  (congrArg (fun slot : L => (q.b * (slot * (q.a * q.b)))) (loopInv_mul_rev q.b (loopInv
      q.c))).symm.trans (s562 q)

private theorem s564 :
    (q.b * ((q.c * (loopInv q.b)) * (q.a * q.b))) = (((q.c * q.a) * q.d) * ((q.b * (loopInv q.c))
      * q.c)) :=
  (congrArg (fun slot : L => (q.b * ((slot * (loopInv q.b)) * (q.a * q.b)))) (loopInv_loopInv
      q.c)).symm.trans (s563 q)

private theorem s565 :
    (q.b * (q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.a * q.b)))))) = (((q.c * q.a) *
      q.d) * ((q.b * (loopInv q.c)) * q.c)) :=
  (congrArg (fun slot : L => (q.b * slot)) (s306 q q.b (q.a * q.b))).symm.trans (s564 q)

private theorem s566 :
    (q.b * ((loopInv q.b) * (q.a * (q.c * q.b)))) = (((q.c * q.a) * q.d) * ((q.b * (loopInv q.c))
      * q.c)) :=
  (congrArg (fun slot : L => (q.b * slot)) ((s559 q).symm)).symm.trans (s565 q)

private theorem s567 :
    (q.a * (q.c * q.b)) = (((q.c * q.a) * q.d) * ((q.b * (loopInv q.c)) * q.c)) :=
  (mul_loopInv_cancel_left q.b (q.a * (q.c * q.b))).symm.trans (s566 q)

private theorem s568 :
    (q.a * (q.c * q.b)) = (((q.c * q.a) * q.d) * (q.c * (q.b * (loopInv q.c)))) :=
  (s567 q).trans (congrArg (fun slot : L => (((q.c * q.a) * q.d) * slot)) (q.comm (q.b * (loopInv
      q.c))).symm)

private theorem s569 :
    (q.a * (q.c * q.b)) = (((q.c * q.a) * q.d) * q.b) :=
  (s568 q).trans (congrArg (fun slot : L => (((q.c * q.a) * q.d) * slot)) (s39 q q.b))

private theorem s570 :
    ((q.a * (q.c * q.b)) * q.d) = ((q.c * q.a) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (slot * q.d)) ((s569 q).symm)).symm.trans (MoufangLoop.moufang_right
      q.d q.b (q.c * q.a))

private theorem s571 :
    ((q.a * (q.c * q.b)) * (q.d * q.d)) = (((q.c * q.a) * (q.d * (q.b * q.d))) * q.d) :=
  (congrArg (fun slot : L => (slot * (q.d * q.d))) ((s569 q).symm)).symm.trans ((s28 q (q.c *
      q.a) q.b q.d).symm)

private theorem s572 :
    ((q.a * (q.b * q.b)) * (q.c * (loopInv q.b))) = ((q.a * q.b) * ((loopInv q.a) * ((q.c * q.a)
      * q.d))) :=
  (s68 q q.a q.b (q.c * (loopInv q.b))).trans (congrArg (fun slot : L => ((q.a * q.b) * ((loopInv
      q.a) * slot))) (s546 q))

private theorem s573 :
    ((q.a * q.c) * q.b) = ((q.a * q.b) * ((loopInv q.a) * ((q.c * q.a) * q.d))) :=
  (s390 q q.a q.b).symm.trans (s572 q)

private theorem s574 :
    ((q.c * q.a) * q.b) = ((q.a * q.b) * ((loopInv q.a) * ((q.c * q.a) * q.d))) :=
  (congrArg (fun slot : L => (slot * q.b)) (q.comm q.a).symm).symm.trans (s573 q)

private theorem s575 :
    ((q.c * q.a) * q.b) = ((q.a * q.b) * (q.a * (q.c * ((loopInv q.a) * q.d)))) :=
  (s574 q).trans (congrArg (fun slot : L => ((q.a * q.b) * slot)) ((s367 q q.a q.d).symm))

private theorem s576 :
    (((q.c * q.a) * q.d) * (loopInv q.c)) = (((q.a * q.b) * q.c) * ((loopInv q.b) * (loopInv
      q.c))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) (s546 q)).symm.trans (s175 q (loopInv q.b)
      (q.a * q.b) q.c)

private theorem s577 :
    (q.c * (q.a * (q.d * (loopInv q.c)))) = (((q.a * q.b) * q.c) * ((loopInv q.b) * (loopInv
      q.c))) :=
  (s191 q q.c q.a q.d).symm.trans (s576 q)

private theorem s578 :
    (q.c * (q.a * (q.d * (loopInv q.c)))) = ((q.c * (q.a * q.b)) * ((loopInv q.b) * (loopInv
      q.c))) :=
  (s577 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.b) * (loopInv q.c)))) (q.comm
      (q.a * q.b)).symm)

private theorem s579 :
    (q.c * (q.a * (q.d * (loopInv q.c)))) = ((q.c * (q.a * q.b)) * ((loopInv q.c) * (loopInv
      q.b))) :=
  (s578 q).trans (congrArg (fun slot : L => ((q.c * (q.a * q.b)) * slot)) (s105 q (loopInv
      q.b)).symm)

private theorem s580 (v0 v101 : L) :
    ((q.c * (v0 * q.c)) * ((loopInv q.c) * (v101 * (loopInv q.c)))) = ((v101 * (q.c * ((loopInv
      v101) * (v0 * v101)))) * (loopInv q.c)) :=
  ((s127 q (v0 * q.c) v101).symm).trans (congrArg (fun slot : L => (slot * (loopInv q.c))) ((s305
      q v101 v0).symm))

private theorem s581 (v0 v1 : L) :
    (q.c * (v0 * (q.c * ((loopInv q.c) * (v1 * (loopInv q.c)))))) = ((v1 * (q.c * ((loopInv v1) *
      (v0 * v1)))) * (loopInv q.c)) :=
  (s3 q q.c v0 ((loopInv q.c) * (v1 * (loopInv q.c)))).symm.trans (s580 q v0 v1)

private theorem s582 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = ((v1 * (q.c * ((loopInv v1) * (v0 * v1)))) * (loopInv
      q.c)) :=
  (congrArg (fun slot : L => (q.c * (v0 * slot))) (mul_loopInv_cancel_left q.c (v1 * (loopInv
      q.c)))).symm.trans (s581 q v0 v1)

private theorem s583 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = ((v1 * q.c) * (((loopInv v1) * (v0 * v1)) * (loopInv
      q.c))) :=
  (s582 q v0 v1).trans (s175 q ((loopInv v1) * (v0 * v1)) v1 q.c)

private theorem s584 (v0 v1 : L) :
    (q.c * (v0 * (v1 * (loopInv q.c)))) = (v1 * (q.c * ((loopInv v1) * ((v0 * v1) * (loopInv
      q.c))))) :=
  (s583 q v0 v1).trans (s458 q v1 (v0 * v1))

private theorem s585 :
    ((q.c * ((q.c * q.a) * q.d)) * ((loopInv q.c) * ((loopInv q.b) * (loopInv q.c)))) = ((q.c *
      (q.a * (loopInv q.b))) * (loopInv q.c)) :=
  ((s127 q ((q.c * q.a) * q.d) (loopInv q.b)).symm).trans (congrArg (fun slot : L => (slot *
      (loopInv q.c))) (s520 q))

private theorem s586 :
    ((q.a * (q.c * (q.c * q.d))) * ((loopInv q.c) * ((loopInv q.b) * (loopInv q.c)))) = ((q.c *
      (q.a * (loopInv q.b))) * (loopInv q.c)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * ((loopInv q.b) * (loopInv q.c))))) ((s255 q
      q.a q.d).symm)).symm.trans (s585 q)

private theorem s587 :
    ((q.a * (q.c * (q.c * q.d))) * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))) = ((q.c *
      (q.a * (loopInv q.b))) * (loopInv q.c)) :=
  (congrArg (fun slot : L => ((q.a * (q.c * (q.c * q.d))) * ((loopInv q.c) * slot))) (s105 q
      (loopInv q.b)).symm).symm.trans (s586 q)

private theorem s588 :
    ((q.a * (q.c * (q.c * q.d))) * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))) = ((loopInv
      q.c) * (q.c * (q.a * (loopInv q.b)))) :=
  (s587 q).trans (s105 q (q.c * (q.a * (loopInv q.b)))).symm

private theorem s589 :
    ((q.a * (q.c * (q.c * q.d))) * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))) = (q.a *
      (loopInv q.b)) :=
  (s588 q).trans (loopInv_mul_cancel_left q.c (q.a * (loopInv q.b)))

private theorem s590 :
    (q.c * (q.a * (q.b * (loopInv q.c)))) = ((q.c * (q.a * (q.d * (loopInv q.c)))) * q.b) :=
  ((s584 q q.a q.b).symm).symm.trans ((s513 q).symm)

private theorem s591 :
    (((loopInv q.a) * (q.b * (loopInv q.c))) * (loopInv q.b)) = ((loopInv q.a) * ((q.a * (q.d *
      (loopInv q.c))) * (loopInv q.a))) :=
  (congrArg (fun slot : L => (((loopInv q.a) * slot) * (loopInv q.b))) (s494 q)).symm.trans (s71
      q (loopInv q.a) (q.a * (q.d * (loopInv q.c))) q.b)

private theorem s592 :
    (((loopInv q.a) * q.b) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv q.a) * ((q.a * (q.d *
      (loopInv q.c))) * (loopInv q.a))) :=
  (s175 q (loopInv q.c) (loopInv q.a) q.b).symm.trans (s591 q)

private theorem s593 :
    (((loopInv q.a) * q.b) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv q.a) * (q.a * ((q.d *
      (loopInv q.c)) * (loopInv q.a)))) :=
  (s592 q).trans (congrArg (fun slot : L => ((loopInv q.a) * slot)) ((s160 q q.a (q.d * (loopInv
      q.c))).symm))

private theorem s594 :
    (((loopInv q.a) * q.b) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv q.a) * (q.a * (q.c *
      (q.d * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.a))))))) :=
  (s593 q).trans (congrArg (fun slot : L => ((loopInv q.a) * (q.a * slot))) ((s181 q q.d (loopInv
      q.a)).symm))

private theorem s595 :
    (((loopInv q.a) * q.b) * ((loopInv q.c) * (loopInv q.b))) = (q.c * (q.d * ((loopInv q.c) *
      ((loopInv q.c) * (loopInv q.a))))) :=
  (s594 q).trans (loopInv_mul_cancel_left q.a (q.c * (q.d * ((loopInv q.c) * ((loopInv q.c) *
      (loopInv q.a))))))

private theorem s596 :
    (((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * q.c) * (q.c * (q.a * (q.d * (loopInv
      q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d)) :=
  ((s151 q q.c (q.c * (q.a * (q.d * (loopInv q.c))))).symm).trans (congrArg (fun slot : L =>
      ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * slot)) (s526 q))

private theorem s597 :
    ((((loopInv (q.a * (q.d * (loopInv q.c)))) * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d *
      (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d))
      :=
  (congrArg (fun slot : L => ((slot * q.c) * (q.c * (q.a * (q.d * (loopInv q.c))))))
      (loopInv_mul_rev q.c (q.a * (q.d * (loopInv q.c))))).symm.trans (s596 q)

private theorem s598 :
    (((((loopInv (q.d * (loopInv q.c))) * (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c * (q.a *
      (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a)
      * q.d)) :=
  (congrArg (fun slot : L => (((slot * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d * (loopInv
      q.c)))))) (loopInv_mul_rev q.a (q.d * (loopInv q.c)))).symm.trans (s597 q)

private theorem s599 :
    ((((((loopInv (loopInv q.c)) * (loopInv q.d)) * (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c
      * (q.a * (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) *
      ((q.c * q.a) * q.d)) :=
  (congrArg (fun slot : L => ((((slot * (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c * (q.a *
      (q.d * (loopInv q.c)))))) (loopInv_mul_rev q.d (loopInv q.c))).symm.trans (s598 q)

private theorem s600 :
    (((((q.c * (loopInv q.d)) * (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d *
      (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d))
      :=
  (congrArg (fun slot : L => (((((slot * (loopInv q.d)) * (loopInv q.a)) * (loopInv q.c)) * q.c)
      * (q.c * (q.a * (q.d * (loopInv q.c)))))) (loopInv_loopInv q.c)).symm.trans (s599 q)

private theorem s601 :
    (((((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b)))) *
      (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d * (loopInv q.c))))) = ((loopInv
      (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d)) :=
  (congrArg (fun slot : L => (((((q.c * slot) * (loopInv q.a)) * (loopInv q.c)) * q.c) * (q.c *
      (q.a * (q.d * (loopInv q.c)))))) ((s219 q).symm)).symm.trans (s600 q)

private theorem s602 :
    (((((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * q.a))) * (q.b *
      (loopInv q.a))) * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d)) :=
  (congrArg (fun slot : L => (((slot * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d * (loopInv
      q.c)))))) (s405 q q.c ((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) q.a
      q.b)).symm.trans (s601 q)

private theorem s603 :
    (((((q.c * (loopInv q.b)) * (q.b * (loopInv q.a))) * (loopInv q.c)) * q.c) * (q.c * (q.a *
      (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a)
      * q.d)) :=
  (congrArg (fun slot : L => (((((q.c * slot) * (q.b * (loopInv q.a))) * (loopInv q.c)) * q.c) *
      (q.c * (q.a * (q.d * (loopInv q.c)))))) (s142 q (loopInv q.b) q.a)).symm.trans (s602 q)

private theorem s604 :
    ((((q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * (loopInv q.a)))))) * (loopInv q.c))
      * q.c) * (q.c * (q.a * (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv
      q.c))))) * ((q.c * q.a) * q.d)) :=
  (congrArg (fun slot : L => (((slot * (loopInv q.c)) * q.c) * (q.c * (q.a * (q.d * (loopInv
      q.c)))))) (s306 q q.b (q.b * (loopInv q.a)))).symm.trans (s603 q)

private theorem s605 :
    ((((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (loopInv q.c)) * q.c) * (q.c * (q.a *
      (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a)
      * q.d)) :=
  (congrArg (fun slot : L => ((((q.b * (q.c * ((loopInv q.b) * slot))) * (loopInv q.c)) * q.c) *
      (q.c * (q.a * (q.d * (loopInv q.c)))))) (loopInv_mul_cancel_left q.b (loopInv
      q.a))).symm.trans (s604 q)

private theorem s606 :
    ((((loopInv q.c) * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * q.c) * (q.c * (q.a *
      (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a)
      * q.d)) :=
  (congrArg (fun slot : L => ((slot * q.c) * (q.c * (q.a * (q.d * (loopInv q.c)))))) (s105 q (q.b
      * (q.c * ((loopInv q.b) * (loopInv q.a))))).symm).symm.trans (s605 q)

private theorem s607 :
    ((q.c * ((loopInv q.c) * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))))) * (q.c * (q.a *
      (q.d * (loopInv q.c))))) = ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a)
      * q.d)) :=
  (congrArg (fun slot : L => (slot * (q.c * (q.a * (q.d * (loopInv q.c)))))) (q.comm ((loopInv
      q.c) * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))))).symm).symm.trans (s606 q)

private theorem s608 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv (q.c * (q.a * (q.d * (loopInv q.c))))) * ((q.c * q.a) * q.d)) :=
  (congrArg (fun slot : L => (slot * (q.c * (q.a * (q.d * (loopInv q.c))))))
      (mul_loopInv_cancel_left q.c (q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))))).symm.trans
      (s607 q)

private theorem s609 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (((loopInv (q.a * (q.d * (loopInv q.c)))) * (loopInv q.c)) * ((q.c * q.a) * q.d)) :=
  (s608 q).trans (congrArg (fun slot : L => (slot * ((q.c * q.a) * q.d))) (loopInv_mul_rev q.c
      (q.a * (q.d * (loopInv q.c)))))

private theorem s610 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((((loopInv (q.d * (loopInv q.c))) * (loopInv q.a)) * (loopInv q.c)) * ((q.c * q.a) * q.d))
      :=
  (s609 q).trans (congrArg (fun slot : L => ((slot * (loopInv q.c)) * ((q.c * q.a) * q.d)))
      (loopInv_mul_rev q.a (q.d * (loopInv q.c))))

private theorem s611 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (((((loopInv (loopInv q.c)) * (loopInv q.d)) * (loopInv q.a)) * (loopInv q.c)) * ((q.c *
      q.a) * q.d)) :=
  (s610 q).trans (congrArg (fun slot : L => (((slot * (loopInv q.a)) * (loopInv q.c)) * ((q.c *
      q.a) * q.d))) (loopInv_mul_rev q.d (loopInv q.c)))

private theorem s612 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((((q.c * (loopInv q.d)) * (loopInv q.a)) * (loopInv q.c)) * ((q.c * q.a) * q.d)) :=
  (s611 q).trans (congrArg (fun slot : L => ((((slot * (loopInv q.d)) * (loopInv q.a)) * (loopInv
      q.c)) * ((q.c * q.a) * q.d))) (loopInv_loopInv q.c))

private theorem s613 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b)))) *
      (loopInv q.a)) * (loopInv q.c)) * ((q.c * q.a) * q.d)) :=
  (s612 q).trans (congrArg (fun slot : L => ((((q.c * slot) * (loopInv q.a)) * (loopInv q.c)) *
      ((q.c * q.a) * q.d))) ((s219 q).symm))

private theorem s614 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((((q.c * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * q.a))) * (q.b *
      (loopInv q.a))) * (loopInv q.c)) * ((q.c * q.a) * q.d)) :=
  (s613 q).trans (congrArg (fun slot : L => ((slot * (loopInv q.c)) * ((q.c * q.a) * q.d))) (s405
      q q.c ((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) q.a q.b))

private theorem s615 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((((q.c * (loopInv q.b)) * (q.b * (loopInv q.a))) * (loopInv q.c)) * ((q.c * q.a) * q.d))
      :=
  (s614 q).trans (congrArg (fun slot : L => ((((q.c * slot) * (q.b * (loopInv q.a))) * (loopInv
      q.c)) * ((q.c * q.a) * q.d))) (s142 q (loopInv q.b) q.a))

private theorem s616 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (((q.b * (q.c * ((loopInv q.b) * ((loopInv q.b) * (q.b * (loopInv q.a)))))) * (loopInv
      q.c)) * ((q.c * q.a) * q.d)) :=
  (s615 q).trans (congrArg (fun slot : L => ((slot * (loopInv q.c)) * ((q.c * q.a) * q.d))) (s306
      q q.b (q.b * (loopInv q.a))))

private theorem s617 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (loopInv q.c)) * ((q.c * q.a) * q.d))
      :=
  (s616 q).trans (congrArg (fun slot : L => (((q.b * (q.c * ((loopInv q.b) * slot))) * (loopInv
      q.c)) * ((q.c * q.a) * q.d))) (loopInv_mul_cancel_left q.b (loopInv q.a)))

private theorem s618 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (((loopInv q.c) * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * ((q.c * q.a) * q.d))
      :=
  (s617 q).trans (congrArg (fun slot : L => (slot * ((q.c * q.a) * q.d))) (s105 q (q.b * (q.c *
      ((loopInv q.b) * (loopInv q.a))))).symm)

private theorem s619 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * ((q.c * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * ((loopInv q.c)
      * ((q.c * q.a) * q.d)))) :=
  (s618 q).trans (s128 q (q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) ((q.c * q.a) * q.d))

private theorem s620 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * ((q.c * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * (((q.c * q.a) *
      q.d) * (loopInv q.c)))) :=
  (s619 q).trans (congrArg (fun slot : L => ((loopInv q.c) * ((q.c * (q.b * (q.c * ((loopInv q.b)
      * (loopInv q.a))))) * slot))) (s105 q ((q.c * q.a) * q.d)))

private theorem s621 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * ((q.c * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * (q.c * (q.a *
      (q.d * (loopInv q.c)))))) :=
  (s620 q).trans (congrArg (fun slot : L => ((loopInv q.c) * ((q.c * (q.b * (q.c * ((loopInv q.b)
      * (loopInv q.a))))) * slot))) (s191 q q.c q.a q.d))

private theorem s622 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * (q.c * (q.c * ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.a *
      (q.d * (loopInv q.c))))))) :=
  (s621 q).trans (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s1 q (q.b * (q.c *
      ((loopInv q.b) * (loopInv q.a)))) (q.a * (q.d * (loopInv q.c)))).symm))

private theorem s623 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * (q.c * (q.c * (1 : L)))) :=
  (s622 q).trans (congrArg (fun slot : L => ((loopInv q.c) * (q.c * (q.c * slot)))) (s504 q))

private theorem s624 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      ((loopInv q.c) * (q.c * q.c)) :=
  (s623 q).trans (congrArg (fun slot : L => ((loopInv q.c) * (q.c * slot))) (Loop.mul_one q.c))

private theorem s625 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (q.c * ((loopInv q.c) * q.c)) :=
  (s624 q).trans (s49 q (loopInv q.c)).symm

private theorem s626 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (q.c * (q.c * (loopInv q.c))) :=
  (s625 q).trans (congrArg (fun slot : L => (q.c * slot)) (q.comm (loopInv q.c)).symm)

private theorem s627 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      (q.c * (1 : L)) :=
  (s626 q).trans (congrArg (fun slot : L => (q.c * slot)) (s6 q q.c))

private theorem s628 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.c * (q.a * (q.d * (loopInv q.c))))) =
      q.c :=
  (s627 q).trans (Loop.mul_one q.c)

private theorem s629 :
    ((loopInv q.a) * ((q.c * q.a) * q.d)) = ((q.d * q.a) * (q.c * (loopInv q.a))) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) ((s539 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.a ((q.d * q.a) * (q.c * (loopInv q.a))))

private theorem s630 :
    (q.a * (q.c * ((loopInv q.a) * q.d))) = ((q.d * q.a) * (q.c * (loopInv q.a))) :=
  ((s367 q q.a q.d).symm).symm.trans (s629 q)

private theorem s631 (v102 : L) :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * v102)) = ((((q.d * q.a) * (q.c * (loopInv q.a))) *
      (loopInv q.a)) * (q.a * v102)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * (slot * v102))) ((s539 q).symm)).symm.trans (s335 q
      ((q.d * q.a) * (q.c * (loopInv q.a))) v102 q.a)

private theorem s632 (v0 : L) :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * v0)) = ((((q.d * q.a) * q.a) * ((loopInv q.a) * (q.c
      * ((loopInv q.a) * (loopInv q.a))))) * (q.a * v0)) :=
  (s631 q v0).trans (congrArg (fun slot : L => (slot * (q.a * v0))) (s192 q q.c (q.d * q.a) q.a))

private theorem s633 (v0 : L) :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * v0)) = (((q.d * (q.a * q.a)) * ((loopInv q.a) * (q.c
      * ((loopInv q.a) * (loopInv q.a))))) * (q.a * v0)) :=
  (s632 q v0).trans (congrArg (fun slot : L => ((slot * ((loopInv q.a) * (q.c * ((loopInv q.a) *
      (loopInv q.a))))) * (q.a * v0))) (rightAlt q q.d q.a))

private theorem s634 (v0 : L) :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * v0)) = (((q.d * (q.a * q.a)) * (q.c * ((loopInv q.a)
      * ((loopInv q.a) * (loopInv q.a))))) * (q.a * v0)) :=
  (s633 q v0).trans (congrArg (fun slot : L => (((q.d * (q.a * q.a)) * slot) * (q.a * v0)))
      ((s240 q q.a).symm))

private theorem s635 (v0 : L) :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * v0)) = ((q.c * (q.d * (loopInv q.a))) * (q.a * v0)) :=
  (s634 q v0).trans (congrArg (fun slot : L => (slot * (q.a * v0))) (s347 q q.d q.a))

private theorem s636 :
    ((q.a * q.b) * ((q.d * q.a) * (q.c * (loopInv q.a)))) = ((q.c * q.a) * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.b) * slot)) (s630 q)).symm.trans ((s575 q).symm)

private theorem s637 :
    ((q.c * (q.b * q.b)) * ((loopInv q.b) * (loopInv q.a))) = ((q.c * q.b) * ((loopInv q.c) *
      (q.c * (q.d * (loopInv q.a))))) :=
  (s68 q q.c q.b ((loopInv q.b) * (loopInv q.a))).trans (congrArg (fun slot : L => ((q.c * q.b) *
      ((loopInv q.c) * slot))) (s543 q))

private theorem s638 :
    (q.b * (q.c * (q.b * ((loopInv q.b) * (loopInv q.a))))) = ((q.c * q.b) * ((loopInv q.c) *
      (q.c * (q.d * (loopInv q.a))))) :=
  (s141 q q.b ((loopInv q.b) * (loopInv q.a))).symm.trans (s637 q)

private theorem s639 :
    (q.b * (q.c * (loopInv q.a))) = ((q.c * q.b) * ((loopInv q.c) * (q.c * (q.d * (loopInv
      q.a))))) :=
  (congrArg (fun slot : L => (q.b * (q.c * slot))) (mul_loopInv_cancel_left q.b (loopInv
      q.a))).symm.trans (s638 q)

private theorem s640 :
    (q.b * (q.c * (loopInv q.a))) = ((q.c * q.b) * (q.d * (loopInv q.a))) :=
  (s639 q).trans (congrArg (fun slot : L => ((q.c * q.b) * slot)) (loopInv_mul_cancel_left q.c
      (q.d * (loopInv q.a))))

private theorem s641 :
    ((q.c * ((loopInv ((loopInv q.b) * (loopInv q.a))) * (loopInv (q.c * q.b)))) * ((loopInv q.c)
      * (q.c * (q.d * (loopInv q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((loopInv ((loopInv q.b) * (loopInv q.a))) * (loopInv (q.c *
      q.b)))) * ((loopInv q.c) * slot))) (s543 q)).symm.trans (s353 q ((loopInv q.b) * (loopInv
      q.a)) (q.c * q.b))

private theorem s642 :
    ((q.c * (((loopInv (loopInv q.a)) * (loopInv (loopInv q.b))) * (loopInv (q.c * q.b)))) *
      ((loopInv q.c) * (q.c * (q.d * (loopInv q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * (slot * (loopInv (q.c * q.b)))) * ((loopInv q.c) * (q.c *
      (q.d * (loopInv q.a)))))) (loopInv_mul_rev (loopInv q.b) (loopInv q.a))).symm.trans (s641
      q)

private theorem s643 :
    ((q.c * ((q.a * (loopInv (loopInv q.b))) * (loopInv (q.c * q.b)))) * ((loopInv q.c) * (q.c *
      (q.d * (loopInv q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((slot * (loopInv (loopInv q.b))) * (loopInv (q.c * q.b))))
      * ((loopInv q.c) * (q.c * (q.d * (loopInv q.a)))))) (loopInv_loopInv q.a)).symm.trans (s642
      q)

private theorem s644 :
    ((q.c * ((q.a * q.b) * (loopInv (q.c * q.b)))) * ((loopInv q.c) * (q.c * (q.d * (loopInv
      q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((q.a * slot) * (loopInv (q.c * q.b)))) * ((loopInv q.c) *
      (q.c * (q.d * (loopInv q.a)))))) (loopInv_loopInv q.b)).symm.trans (s643 q)

private theorem s645 :
    ((q.c * ((q.a * q.b) * ((loopInv q.b) * (loopInv q.c)))) * ((loopInv q.c) * (q.c * (q.d *
      (loopInv q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((q.a * q.b) * slot)) * ((loopInv q.c) * (q.c * (q.d *
      (loopInv q.a)))))) (loopInv_mul_rev q.c q.b)).symm.trans (s644 q)

private theorem s646 :
    ((q.c * ((q.a * q.b) * ((loopInv q.c) * (loopInv q.b)))) * ((loopInv q.c) * (q.c * (q.d *
      (loopInv q.a))))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((q.a * q.b) * slot)) * ((loopInv q.c) * (q.c * (q.d *
      (loopInv q.a)))))) (s105 q (loopInv q.b)).symm).symm.trans (s645 q)

private theorem s647 :
    ((q.c * ((q.a * q.b) * ((loopInv q.c) * (loopInv q.b)))) * (q.d * (loopInv q.a))) = (1 : L) :=
  (congrArg (fun slot : L => ((q.c * ((q.a * q.b) * ((loopInv q.c) * (loopInv q.b)))) * slot))
      (loopInv_mul_cancel_left q.c (q.d * (loopInv q.a)))).symm.trans (s646 q)

private theorem s648 :
    ((q.c * ((loopInv q.a) * q.b)) * (loopInv q.b)) = (q.c * (q.d * (loopInv q.a))) :=
  (s188 q (loopInv q.a) q.c q.b).trans (s543 q)

private theorem s649 :
    ((loopInv (loopInv q.a)) * ((q.b * (q.c * (loopInv q.a))) * (loopInv (loopInv q.a)))) =
      (((loopInv (loopInv q.a)) * (q.c * q.b)) * q.d) :=
  (congrArg (fun slot : L => ((loopInv (loopInv q.a)) * (slot * (loopInv (loopInv q.a))))) ((s640
      q).symm)).symm.trans ((s93 q q.d (loopInv q.a) (q.c * q.b)).symm)

private theorem s650 :
    (q.a * ((q.b * (q.c * (loopInv q.a))) * (loopInv (loopInv q.a)))) = (((loopInv (loopInv q.a))
      * (q.c * q.b)) * q.d) :=
  (congrArg (fun slot : L => (slot * ((q.b * (q.c * (loopInv q.a))) * (loopInv (loopInv q.a)))))
      (loopInv_loopInv q.a)).symm.trans (s649 q)

private theorem s651 :
    (q.a * ((q.b * (q.c * (loopInv q.a))) * q.a)) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  (congrArg (fun slot : L => (q.a * ((q.b * (q.c * (loopInv q.a))) * slot))) (loopInv_loopInv
      q.a)).symm.trans (s650 q)

private theorem s652 :
    (q.a * ((q.b * (loopInv q.a)) * (q.a * q.c))) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  (congrArg (fun slot : L => (q.a * slot)) ((s193 q q.c q.b q.a).symm)).symm.trans (s651 q)

private theorem s653 :
    (q.a * ((q.b * (loopInv q.a)) * (q.c * q.a))) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  (congrArg (fun slot : L => (q.a * ((q.b * (loopInv q.a)) * slot))) (q.comm
      q.a).symm).symm.trans (s652 q)

private theorem s654 :
    (q.a * ((q.a * q.c) * ((loopInv q.a) * q.b))) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  (congrArg (fun slot : L => (q.a * slot)) (s357 q q.b q.a)).symm.trans (s653 q)

private theorem s655 :
    (q.a * ((q.c * q.a) * ((loopInv q.a) * q.b))) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  (congrArg (fun slot : L => (q.a * (slot * ((loopInv q.a) * q.b)))) (q.comm
      q.a).symm).symm.trans (s654 q)

private theorem s656 :
    (q.c * (q.a * (q.a * ((loopInv q.a) * q.b)))) = (((loopInv (loopInv q.a)) * (q.c * q.b)) *
      q.d) :=
  ((s320 q q.a ((loopInv q.a) * q.b)).symm).symm.trans (s655 q)

private theorem s657 :
    (q.c * (q.a * q.b)) = (((loopInv (loopInv q.a)) * (q.c * q.b)) * q.d) :=
  (congrArg (fun slot : L => (q.c * (q.a * slot))) (mul_loopInv_cancel_left q.a q.b)).symm.trans
      (s656 q)

private theorem s658 :
    (q.c * (q.a * q.b)) = ((q.a * (q.c * q.b)) * q.d) :=
  (s657 q).trans (congrArg (fun slot : L => ((slot * (q.c * q.b)) * q.d)) (loopInv_loopInv q.a))

private theorem s659 :
    (q.c * (q.a * q.b)) = ((q.c * q.a) * (q.d * (q.b * q.d))) :=
  (s658 q).trans (s570 q)

private theorem s660 :
    ((q.c * (q.a * q.b)) * q.d) = ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => (slot * q.d)) ((s659 q).symm)).symm.trans ((s571 q).symm)

private theorem s661 :
    ((q.c * q.a) * q.b) = ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (q.assoc).symm.trans (s660 q)

private theorem s662 :
    ((q.a * (q.c * q.b)) * q.d) = (q.c * (q.a * q.b)) :=
  (s570 q).trans ((s659 q).symm)

private theorem s663 :
    (((q.c * (q.a * q.b)) * (loopInv (q.c * q.b))) * ((loopInv q.a) * ((q.a * (q.c * q.b)) *
      q.d))) = ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => ((slot * (loopInv (q.c * q.b))) * ((loopInv q.a) * ((q.a * (q.c *
      q.b)) * q.d)))) (s662 q)).symm.trans (s112 q q.a (q.c * q.b) q.d)

private theorem s664 :
    (((q.c * (q.a * q.b)) * ((loopInv q.b) * (loopInv q.c))) * ((loopInv q.a) * ((q.a * (q.c *
      q.b)) * q.d))) = ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => (((q.c * (q.a * q.b)) * slot) * ((loopInv q.a) * ((q.a * (q.c *
      q.b)) * q.d)))) (loopInv_mul_rev q.c q.b)).symm.trans (s663 q)

private theorem s665 :
    (((q.c * (q.a * q.b)) * ((loopInv q.c) * (loopInv q.b))) * ((loopInv q.a) * ((q.a * (q.c *
      q.b)) * q.d))) = ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => (((q.c * (q.a * q.b)) * slot) * ((loopInv q.a) * ((q.a * (q.c *
      q.b)) * q.d)))) (s105 q (loopInv q.b)).symm).symm.trans (s664 q)

private theorem s666 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((loopInv q.a) * ((q.a * (q.c * q.b)) * q.d))) =
      ((q.a * (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.a) * ((q.a * (q.c * q.b)) * q.d)))) ((s579
      q).symm)).symm.trans (s665 q)

private theorem s667 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((loopInv q.a) * (q.c * (q.a * q.b)))) = ((q.a *
      (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((loopInv q.a) * slot)))
      (s662 q)).symm.trans (s666 q)

private theorem s668 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((q.a * q.c) * ((loopInv q.a) * q.b))) = ((q.a *
      (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (q.d * (loopInv q.c)))) * slot)) ((s304 q q.a
      q.b).symm)).symm.trans (s667 q)

private theorem s669 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((q.c * q.a) * ((loopInv q.a) * q.b))) = ((q.a *
      (q.c * q.b)) * (q.d * q.d)) :=
  (congrArg (fun slot : L => ((q.c * (q.a * (q.d * (loopInv q.c)))) * (slot * ((loopInv q.a) *
      q.b)))) (q.comm q.a).symm).symm.trans (s668 q)

private theorem s670 :
    ((q.c * (q.a * (q.d * (loopInv q.c)))) * ((q.c * q.a) * ((loopInv q.a) * q.b))) = ((q.c *
      q.a) * q.b) :=
  (s669 q).trans ((s661 q).symm)

private theorem s671 :
    ((loopInv (q.c * q.a)) * (q.c * (q.a * q.b))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv (q.c * q.a)) * slot)) ((s659 q).symm)).symm.trans
      (loopInv_mul_cancel_left (q.c * q.a) (q.d * (q.b * q.d)))

private theorem s672 :
    (((loopInv q.a) * (loopInv q.c)) * (q.c * (q.a * q.b))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => (slot * (q.c * (q.a * q.b)))) (loopInv_mul_rev q.c q.a)).symm.trans
      (s671 q)

private theorem s673 :
    (((loopInv q.c) * (loopInv q.a)) * (q.c * (q.a * q.b))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => (slot * (q.c * (q.a * q.b)))) (s105 q (loopInv
      q.a)).symm).symm.trans (s672 q)

private theorem s674 :
    ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) * ((loopInv q.c) * (q.c *
      (q.a * q.b))))))) = (q.d * (q.b * q.d)) :=
  ((s336 q q.a q.c (q.c * (q.a * q.b))).symm).symm.trans (s673 q)

private theorem s675 :
    ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) * (q.a * q.b))))) = (q.d *
      (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) *
      slot))))) (loopInv_mul_cancel_left q.c (q.a * q.b))).symm.trans (s674 q)

private theorem s676 :
    ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * q.b))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * slot))))
      (loopInv_mul_cancel_left q.a q.b)).symm.trans (s675 q)

private theorem s677 :
    ((loopInv q.c) * (q.a * (q.c * ((loopInv q.a) * q.b)))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s367 q q.a q.b).symm)).symm.trans (s676 q)

private theorem s678 :
    ((loopInv q.c) * ((q.b * q.a) * (q.c * (loopInv q.a)))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (s386 q)).symm.trans (s677 q)

private theorem s679 :
    (q.c * (q.d * (loopInv q.a))) = (q.c * (q.c * (((loopInv q.a) * q.b) * ((loopInv q.c) *
      (loopInv q.b))))) :=
  (s648 q).symm.trans (s50 q (loopInv q.b) ((loopInv q.a) * q.b))

private theorem s680 :
    (q.c * (q.d * (loopInv q.a))) = (q.c * (q.c * (q.c * (q.d * ((loopInv q.c) * ((loopInv q.c) *
      (loopInv q.a))))))) :=
  (s679 q).trans (congrArg (fun slot : L => (q.c * (q.c * slot))) (s595 q))

private theorem s681 :
    (q.c * (q.d * (loopInv q.a))) = (q.d * ((loopInv q.c) * (q.c * (q.c * (loopInv q.a))))) :=
  (s680 q).trans (s281 q q.d (loopInv q.c) (loopInv q.a))

private theorem s682 :
    (q.c * (q.d * (loopInv q.a))) = (q.d * (q.c * (loopInv q.a))) :=
  (s681 q).trans (congrArg (fun slot : L => (q.d * slot)) (loopInv_mul_cancel_left q.c (q.c *
      (loopInv q.a))))

private theorem s683 :
    ((q.c * (q.d * (loopInv q.a))) * (loopInv (q.c * (loopInv q.a)))) = q.d :=
  (congrArg (fun slot : L => (slot * (loopInv (q.c * (loopInv q.a))))) ((s682
      q).symm)).symm.trans (mul_loopInv_cancel_right q.d (q.c * (loopInv q.a)))

private theorem s684 :
    ((q.c * (q.d * (loopInv q.a))) * ((loopInv (loopInv q.a)) * (loopInv q.c))) = q.d :=
  (congrArg (fun slot : L => ((q.c * (q.d * (loopInv q.a))) * slot)) (loopInv_mul_rev q.c
      (loopInv q.a))).symm.trans (s683 q)

private theorem s685 :
    ((q.c * (q.d * (loopInv q.a))) * (q.a * (loopInv q.c))) = q.d :=
  (congrArg (fun slot : L => ((q.c * (q.d * (loopInv q.a))) * (slot * (loopInv q.c))))
      (loopInv_loopInv q.a)).symm.trans (s684 q)

private theorem s686 :
    ((loopInv q.a) * (((q.c * q.a) * q.d) * (loopInv q.c))) = q.d :=
  ((s635 q (loopInv q.c)).symm).symm.trans (s685 q)

private theorem s687 :
    ((loopInv q.a) * (q.c * (q.a * (q.d * (loopInv q.c))))) = q.d :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s191 q q.c q.a q.d)).symm.trans (s686 q)

private theorem s688 :
    ((q.a * q.c) * ((loopInv q.a) * (q.d * (loopInv q.c)))) = q.d :=
  ((s304 q q.a (q.d * (loopInv q.c))).symm).symm.trans (s687 q)

private theorem s689 :
    ((q.c * q.a) * ((loopInv q.a) * (q.d * (loopInv q.c)))) = q.d :=
  (congrArg (fun slot : L => (slot * ((loopInv q.a) * (q.d * (loopInv q.c))))) (q.comm
      q.a).symm).symm.trans (s688 q)

private theorem s690 :
    ((loopInv (loopInv q.a)) * ((q.c * (q.d * (loopInv q.a))) * (loopInv (loopInv q.a)))) =
      (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => ((loopInv (loopInv q.a)) * (slot * (loopInv (loopInv q.a))))) ((s682
      q).symm)).symm.trans ((s93 q q.c (loopInv q.a) q.d).symm)

private theorem s691 :
    (q.a * ((q.c * (q.d * (loopInv q.a))) * (loopInv (loopInv q.a)))) = (((loopInv (loopInv q.a))
      * q.d) * q.c) :=
  (congrArg (fun slot : L => (slot * ((q.c * (q.d * (loopInv q.a))) * (loopInv (loopInv q.a)))))
      (loopInv_loopInv q.a)).symm.trans (s690 q)

private theorem s692 :
    (q.a * ((q.c * (q.d * (loopInv q.a))) * q.a)) = (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => (q.a * ((q.c * (q.d * (loopInv q.a))) * slot))) (loopInv_loopInv
      q.a)).symm.trans (s691 q)

private theorem s693 :
    (q.a * ((q.c * (loopInv q.a)) * (q.a * q.d))) = (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => (q.a * slot)) ((s193 q q.d q.c q.a).symm)).symm.trans (s692 q)

private theorem s694 :
    (q.a * (q.a * (q.c * ((loopInv q.a) * ((loopInv q.a) * (q.a * q.d)))))) = (((loopInv (loopInv
      q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => (q.a * slot)) (s306 q q.a (q.a * q.d))).symm.trans (s693 q)

private theorem s695 :
    (q.a * (q.a * (q.c * ((loopInv q.a) * q.d)))) = (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => (q.a * (q.a * (q.c * ((loopInv q.a) * slot)))))
      (loopInv_mul_cancel_left q.a q.d)).symm.trans (s694 q)

private theorem s696 :
    (q.a * ((q.d * q.a) * (q.c * (loopInv q.a)))) = (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  (congrArg (fun slot : L => (q.a * slot)) (s630 q)).symm.trans (s695 q)

private theorem s697 :
    ((q.c * q.a) * q.d) = (((loopInv (loopInv q.a)) * q.d) * q.c) :=
  ((s539 q).symm).symm.trans (s696 q)

private theorem s698 :
    ((q.c * q.a) * q.d) = ((q.a * q.d) * q.c) :=
  (s697 q).trans (congrArg (fun slot : L => ((slot * q.d) * q.c)) (loopInv_loopInv q.a))

private theorem s699 :
    ((q.c * q.a) * q.d) = (q.c * (q.a * q.d)) :=
  (s698 q).trans (q.comm (q.a * q.d)).symm

private theorem s700 :
    ((q.c * (q.d * (loopInv q.a))) * (loopInv (loopInv q.a))) = ((q.d * (loopInv q.a)) *
      ((loopInv (loopInv q.a)) * q.c)) :=
  (congrArg (fun slot : L => (slot * (loopInv (loopInv q.a)))) ((s682 q).symm)).symm.trans (s188
      q q.c q.d (loopInv q.a))

private theorem s701 :
    ((q.c * (q.d * (loopInv q.a))) * q.a) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.c)) :=
  (congrArg (fun slot : L => ((q.c * (q.d * (loopInv q.a))) * slot)) (loopInv_loopInv
      q.a)).symm.trans (s700 q)

private theorem s702 :
    ((q.c * (loopInv q.a)) * (q.a * q.d)) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.c)) :=
  ((s193 q q.d q.c q.a).symm).symm.trans (s701 q)

private theorem s703 :
    (q.a * (q.c * ((loopInv q.a) * ((loopInv q.a) * (q.a * q.d))))) = ((q.d * (loopInv q.a)) *
      ((loopInv (loopInv q.a)) * q.c)) :=
  (s306 q q.a (q.a * q.d)).symm.trans (s702 q)

private theorem s704 :
    (q.a * (q.c * ((loopInv q.a) * q.d))) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.c)) :=
  (congrArg (fun slot : L => (q.a * (q.c * ((loopInv q.a) * slot)))) (loopInv_mul_cancel_left q.a
      q.d)).symm.trans (s703 q)

private theorem s705 :
    ((q.d * q.a) * (q.c * (loopInv q.a))) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.c)) :=
  (s630 q).symm.trans (s704 q)

private theorem s706 :
    ((q.d * q.a) * (q.c * (loopInv q.a))) = ((q.d * (loopInv q.a)) * (q.a * q.c)) :=
  (s705 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.a)) * (slot * q.c)))
      (loopInv_loopInv q.a))

private theorem s707 :
    ((q.d * q.a) * (q.c * (loopInv q.a))) = ((q.d * (loopInv q.a)) * (q.c * q.a)) :=
  (s706 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.a)) * slot)) (q.comm q.a).symm)

private theorem s708 :
    ((q.d * q.a) * (q.c * (loopInv q.a))) = ((q.a * q.c) * ((loopInv q.a) * q.d)) :=
  (s707 q).trans (s357 q q.d q.a)

private theorem s709 :
    ((q.d * q.a) * (q.c * (loopInv q.a))) = ((q.c * q.a) * ((loopInv q.a) * q.d)) :=
  (s708 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.a) * q.d))) (q.comm q.a).symm)

private theorem s710 :
    ((q.c * (q.a * q.d)) * (q.b * (loopInv q.c))) = (q.a * q.b) :=
  (congrArg (fun slot : L => (slot * (q.b * (loopInv q.c)))) (s699 q)).symm.trans (s537 q)

private theorem s711 :
    (q.c * (q.c * (q.a * q.d))) = (q.a * (q.c * (q.c * q.d))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s699 q)).symm.trans ((s255 q q.a q.d).symm)

private theorem s712 :
    ((q.c * (q.a * q.d)) * (loopInv q.c)) = (q.c * (q.a * (q.d * (loopInv q.c)))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) (s699 q)).symm.trans (s191 q q.c q.a q.d)

private theorem s713 :
    (q.c * ((q.a * q.d) * (loopInv q.c))) = (q.c * (q.a * (q.d * (loopInv q.c)))) :=
  ((s160 q q.c (q.a * q.d)).symm).symm.trans (s712 q)

private theorem s714 :
    (q.a * q.d) = (q.c * (q.a * (q.d * (loopInv q.c)))) :=
  (s39 q (q.a * q.d)).symm.trans (s713 q)

private theorem s715 :
    ((q.c * (q.c * (q.a * q.d))) * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))) = (q.a *
      (loopInv q.b)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b))))) ((s711
      q).symm)).symm.trans (s589 q)

private theorem s716 :
    (q.c * ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))))) = (q.a *
      (loopInv q.b)) :=
  (s80 q (q.a * q.d) ((loopInv q.c) * ((loopInv q.c) * (loopInv q.b)))).symm.trans (s715 q)

private theorem s717 :
    (q.c * ((q.a * q.d) * ((loopInv q.c) * (loopInv q.b)))) = (q.a * (loopInv q.b)) :=
  (congrArg (fun slot : L => (q.c * ((q.a * q.d) * slot))) (mul_loopInv_cancel_left q.c ((loopInv
      q.c) * (loopInv q.b)))).symm.trans (s716 q)

private theorem s718 :
    ((q.a * q.d) * ((q.c * q.a) * ((loopInv q.a) * q.b))) = ((q.c * q.a) * q.b) :=
  (congrArg (fun slot : L => (slot * ((q.c * q.a) * ((loopInv q.a) * q.b)))) ((s714
      q).symm)).symm.trans (s670 q)

private theorem s719 :
    ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * (q.a * q.d)) = q.c :=
  (congrArg (fun slot : L => ((q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))) * slot)) ((s714
      q).symm)).symm.trans (s628 q)

private theorem s720 :
    ((q.a * q.d) * q.b) = (q.c * (q.a * (q.b * (loopInv q.c)))) :=
  (congrArg (fun slot : L => (slot * q.b)) ((s714 q).symm)).symm.trans ((s590 q).symm)

private theorem s721 :
    ((q.c * (q.a * q.b)) * ((loopInv q.c) * (loopInv q.b))) = (q.a * q.d) :=
  ((s579 q).symm).trans ((s714 q).symm)

private theorem s722 :
    ((q.c * q.b) * (q.a * (loopInv q.c))) = (q.b * (q.a * q.d)) :=
  ((s517 q).symm).trans (congrArg (fun slot : L => (q.b * slot)) ((s714 q).symm))

private theorem s723 :
    ((loopInv q.c) * (q.a * q.d)) = (q.a * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s714 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.c (q.a * (q.d * (loopInv q.c))))

private theorem s724 :
    ((q.a * q.d) * (loopInv q.c)) = (q.a * (q.d * (loopInv q.c))) :=
  (s105 q (q.a * q.d)).symm.trans (s723 q)

private theorem s725 :
    ((loopInv (q.c * q.a)) * q.d) = ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv (q.c * q.a)) * slot)) (s689 q)).symm.trans
      (loopInv_mul_cancel_left (q.c * q.a) ((loopInv q.a) * (q.d * (loopInv q.c))))

private theorem s726 :
    (((loopInv q.a) * (loopInv q.c)) * q.d) = ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => (slot * q.d)) (loopInv_mul_rev q.c q.a)).symm.trans (s725 q)

private theorem s727 :
    (((loopInv q.c) * (loopInv q.a)) * q.d) = ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => (slot * q.d)) (s105 q (loopInv q.a)).symm).symm.trans (s726 q)

private theorem s728 :
    ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) * ((loopInv q.c) * q.d))))) =
      ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  ((s336 q q.a q.c q.d).symm).symm.trans (s727 q)

private theorem s729 :
    ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) * (q.d * (loopInv q.c)))))) =
      ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * ((loopInv q.a) * ((q.c * q.a) * ((loopInv q.a) *
      slot))))) (s105 q q.d)).symm.trans (s728 q)

private theorem s730 :
    ((loopInv q.c) * ((loopInv q.a) * q.d)) = ((loopInv q.a) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.c) * ((loopInv q.a) * slot))) (s689 q)).symm.trans (s729 q)

private theorem s731 :
    (q.c * q.d) = (q.a * (q.c * (q.c * ((loopInv q.a) * (q.d * (loopInv q.c)))))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s689 q)).symm.trans ((s255 q q.a ((loopInv q.a) *
      (q.d * (loopInv q.c)))).symm)

private theorem s732 :
    (q.c * q.d) = (q.a * (q.c * (q.c * ((loopInv q.c) * ((loopInv q.a) * q.d))))) :=
  (s731 q).trans (congrArg (fun slot : L => (q.a * (q.c * (q.c * slot)))) ((s730 q).symm))

private theorem s733 :
    (q.c * q.d) = (q.a * (q.c * ((loopInv q.a) * q.d))) :=
  (s732 q).trans (congrArg (fun slot : L => (q.a * (q.c * slot))) (mul_loopInv_cancel_left q.c
      ((loopInv q.a) * q.d)))

private theorem s734 :
    (q.c * q.d) = ((q.d * q.a) * (q.c * (loopInv q.a))) :=
  (s733 q).trans (s630 q)

private theorem s735 :
    ((q.c * q.a) * ((loopInv q.a) * q.d)) = (q.c * q.d) :=
  ((s709 q).symm).trans ((s734 q).symm)

private theorem s736 :
    ((q.a * q.b) * (q.c * q.d)) = ((q.c * q.a) * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.b) * slot)) ((s734 q).symm)).symm.trans (s636 q)

private theorem s737 :
    (q.a * (q.c * ((loopInv q.a) * q.d))) = (q.c * q.d) :=
  (s630 q).trans ((s734 q).symm)

private theorem s738 :
    ((loopInv q.c) * (q.d * ((q.c * q.a) * q.b))) = (q.d * ((q.a * q.b) * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * (q.d * slot))) (s736 q)).symm.trans (s288 q q.d
      (q.a * q.b))

private theorem s739 :
    ((q.d * ((q.c * q.a) * q.b)) * (loopInv q.c)) = (q.d * ((q.a * q.b) * q.d)) :=
  (s105 q (q.d * ((q.c * q.a) * q.b))).symm.trans (s738 q)

private theorem s740 :
    ((q.d * q.c) * (q.a * (q.b * (loopInv q.c)))) = (q.d * ((q.a * q.b) * q.d)) :=
  (s408 q q.d q.c q.a q.b).symm.trans (s739 q)

private theorem s741 :
    ((q.c * q.d) * (q.a * (q.b * (loopInv q.c)))) = (q.d * ((q.a * q.b) * q.d)) :=
  (congrArg (fun slot : L => (slot * (q.a * (q.b * (loopInv q.c))))) (q.comm
      q.d).symm).symm.trans (s740 q)

private theorem s742 :
    (((q.c * q.a) * q.b) * (loopInv q.c)) = (((q.a * q.b) * q.c) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.c))) (s736 q)).symm.trans (s175 q q.d (q.a * q.b)
      q.c)

private theorem s743 :
    (q.c * (q.a * (q.b * (loopInv q.c)))) = (((q.a * q.b) * q.c) * (q.d * (loopInv q.c))) :=
  (s191 q q.c q.a q.b).symm.trans (s742 q)

private theorem s744 :
    ((q.a * q.d) * q.b) = (((q.a * q.b) * q.c) * (q.d * (loopInv q.c))) :=
  ((s720 q).symm).symm.trans (s743 q)

private theorem s745 :
    ((q.a * q.d) * q.b) = ((q.c * (q.a * q.b)) * (q.d * (loopInv q.c))) :=
  (s744 q).trans (congrArg (fun slot : L => (slot * (q.d * (loopInv q.c)))) (q.comm (q.a *
      q.b)).symm)

private theorem s746 :
    (q.d * ((q.a * q.d) * q.b)) = ((q.c * q.d) * (q.a * (q.b * (loopInv q.c)))) :=
  (congrArg (fun slot : L => (q.d * slot)) ((s745 q).symm)).symm.trans ((s443 q).symm)

private theorem s747 :
    (q.d * ((q.a * q.d) * q.b)) = (q.d * ((q.a * q.b) * q.d)) :=
  (s746 q).trans (s741 q)

private theorem s748 :
    (q.c * (q.a * q.b)) = ((q.a * q.d) * (q.c * (q.c * (q.b * (loopInv q.c))))) :=
  (congrArg (fun slot : L => (q.c * slot)) (s710 q)).symm.trans ((s255 q (q.a * q.d) (q.b *
      (loopInv q.c))).symm)

private theorem s749 :
    (q.c * (q.a * q.b)) = ((q.a * q.d) * (q.c * q.b)) :=
  (s748 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (q.c * slot))) (s39 q q.b))

private theorem s750 :
    ((q.c * (q.a * q.b)) * q.d) = (q.a * (q.d * ((q.c * q.b) * q.d))) :=
  (congrArg (fun slot : L => (slot * q.d)) ((s749 q).symm)).symm.trans (MoufangLoop.moufang_right
      q.d (q.c * q.b) q.a)

private theorem s751 :
    ((q.c * q.a) * q.b) = (q.a * (q.d * ((q.c * q.b) * q.d))) :=
  (q.assoc).symm.trans (s750 q)

private theorem s752 :
    ((q.c * (q.a * q.b)) * (q.a * q.d)) = ((q.a * q.d) * ((q.c * q.b) * (q.a * q.d))) :=
  (congrArg (fun slot : L => (slot * (q.a * q.d))) ((s749 q).symm)).symm.trans
      (MoufangLoop.flexible (q.a * q.d) (q.c * q.b))

private theorem s753 :
    ((q.a * (q.d * q.d)) * (q.c * q.b)) = ((q.a * q.d) * ((loopInv q.a) * (q.c * (q.a * q.b)))) :=
  (s68 q q.a q.d (q.c * q.b)).trans (congrArg (fun slot : L => ((q.a * q.d) * ((loopInv q.a) *
      slot))) ((s749 q).symm))

private theorem s754 :
    ((q.a * (q.d * q.d)) * (q.c * q.b)) = ((q.a * q.d) * ((q.a * q.c) * ((loopInv q.a) * q.b))) :=
  (s753 q).trans (congrArg (fun slot : L => ((q.a * q.d) * slot)) ((s304 q q.a q.b).symm))

private theorem s755 :
    ((q.a * (q.d * q.d)) * (q.c * q.b)) = ((q.a * q.d) * ((q.c * q.a) * ((loopInv q.a) * q.b))) :=
  (s754 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (slot * ((loopInv q.a) * q.b))))
      (q.comm q.a).symm)

private theorem s756 :
    ((q.a * (q.d * q.d)) * (q.c * q.b)) = ((q.c * q.a) * q.b) :=
  (s755 q).trans (s718 q)

private theorem s757 :
    ((q.b * (q.a * q.d)) * (loopInv (q.a * (loopInv q.c)))) = (q.c * q.b) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.a * (loopInv q.c))))) (s722 q)).symm.trans
      (mul_loopInv_cancel_right (q.c * q.b) (q.a * (loopInv q.c)))

private theorem s758 :
    ((q.b * (q.a * q.d)) * ((loopInv (loopInv q.c)) * (loopInv q.a))) = (q.c * q.b) :=
  (congrArg (fun slot : L => ((q.b * (q.a * q.d)) * slot)) (loopInv_mul_rev q.a (loopInv
      q.c))).symm.trans (s757 q)

private theorem s759 :
    ((q.b * (q.a * q.d)) * (q.c * (loopInv q.a))) = (q.c * q.b) :=
  (congrArg (fun slot : L => ((q.b * (q.a * q.d)) * (slot * (loopInv q.a)))) (loopInv_loopInv
      q.c)).symm.trans (s758 q)

private theorem s760 :
    ((q.c * q.b) * (q.a * q.d)) = (q.b * ((q.a * q.d) * ((q.c * (loopInv q.a)) * (q.a * q.d)))) :=
  (congrArg (fun slot : L => (slot * (q.a * q.d))) (s759 q)).symm.trans
      (MoufangLoop.moufang_right (q.a * q.d) (q.c * (loopInv q.a)) q.b)

private theorem s761 :
    ((q.c * q.b) * (q.a * q.d)) = (q.b * ((q.a * q.d) * (q.a * (q.c * ((loopInv q.a) * ((loopInv
      q.a) * (q.a * q.d))))))) :=
  (s760 q).trans (congrArg (fun slot : L => (q.b * ((q.a * q.d) * slot))) (s306 q q.a (q.a * q.d)))

private theorem s762 :
    ((q.c * q.b) * (q.a * q.d)) = (q.b * ((q.a * q.d) * (q.a * (q.c * ((loopInv q.a) * q.d))))) :=
  (s761 q).trans (congrArg (fun slot : L => (q.b * ((q.a * q.d) * (q.a * (q.c * ((loopInv q.a) *
      slot)))))) (loopInv_mul_cancel_left q.a q.d))

private theorem s763 :
    ((q.c * q.b) * (q.a * q.d)) = (q.b * ((q.a * q.d) * (q.c * q.d))) :=
  (s762 q).trans (congrArg (fun slot : L => (q.b * ((q.a * q.d) * slot))) (s737 q))

private theorem s764 :
    ((loopInv q.a) * ((q.a * q.d) * q.c)) = ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * ((q.a * q.d) * slot))) (s719 q)).symm.trans ((s10 q
      q.a q.d (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))).symm)

private theorem s765 :
    ((loopInv q.a) * (q.c * (q.a * q.d))) = ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (q.comm (q.a * q.d)).symm).symm.trans (s764 q)

private theorem s766 :
    ((q.a * q.c) * ((loopInv q.a) * q.d)) = ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d)) :=
  ((s304 q q.a q.d).symm).symm.trans (s765 q)

private theorem s767 :
    ((q.c * q.a) * ((loopInv q.a) * q.d)) = ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.a) * q.d))) (q.comm q.a).symm).symm.trans (s766 q)

private theorem s768 :
    (q.c * q.d) = ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv q.a))))) * (q.a * q.d)) :=
  (s735 q).symm.trans (s767 q)

private theorem s769 :
    ((q.a * (q.d * q.d)) * q.c) = ((q.a * q.d) * ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d))) :=
  (congrArg (fun slot : L => ((q.a * (q.d * q.d)) * slot)) (s719 q)).symm.trans (s99 q q.a q.d
      (q.b * (q.c * ((loopInv q.b) * (loopInv q.a)))))

private theorem s770 :
    (q.c * (q.a * (q.d * q.d))) = ((q.a * q.d) * ((q.d * (q.b * (q.c * ((loopInv q.b) * (loopInv
      q.a))))) * (q.a * q.d))) :=
  (q.comm (q.a * (q.d * q.d))).symm.symm.trans (s769 q)

private theorem s771 :
    (q.c * (q.a * (q.d * q.d))) = ((q.a * q.d) * (q.c * q.d)) :=
  (s770 q).trans (congrArg (fun slot : L => ((q.a * q.d) * slot)) ((s768 q).symm))

private theorem s772 :
    (q.b * (q.c * (q.a * (q.d * q.d)))) = ((q.c * q.b) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.b * slot)) ((s771 q).symm)).symm.trans ((s763 q).symm)

private theorem s773 :
    ((q.a * q.d) * (q.b * (q.c * (q.a * (q.d * q.d))))) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((q.a * q.d) * slot)) ((s772 q).symm)).symm.trans ((s752 q).symm)

private theorem s774 :
    (((q.c * (q.a * q.b)) * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))) = ((q.c *
      (q.a * q.b)) * (q.a * q.d)) :=
  (leftAlt q (q.c * (q.a * q.b)) ((loopInv q.c) * (loopInv q.b))).trans (congrArg (fun slot : L
      => ((q.c * (q.a * q.b)) * slot)) (s721 q))

private theorem s775 :
    ((q.c * ((q.a * q.b) * (q.c * (q.a * q.b)))) * ((loopInv q.c) * (loopInv q.b))) = ((q.c *
      (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * (loopInv q.b)))) ((s168 q q.c (q.a *
      q.b)).symm)).symm.trans (s774 q)

private theorem s776 :
    ((q.c * (q.c * ((q.a * q.b) * (q.a * q.b)))) * ((loopInv q.c) * (loopInv q.b))) = ((q.c *
      (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((q.c * slot) * ((loopInv q.c) * (loopInv q.b)))) (s47 q (q.a *
      q.b)).symm).symm.trans (s775 q)

private theorem s777 :
    ((q.c * (q.c * (q.a * (q.b * (q.a * q.b))))) * ((loopInv q.c) * (loopInv q.b))) = ((q.c *
      (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((q.c * (q.c * slot)) * ((loopInv q.c) * (loopInv q.b)))) ((s168 q
      q.a q.b).symm)).symm.trans (s776 q)

private theorem s778 :
    (q.c * ((q.a * (q.b * (q.a * q.b))) * (q.c * ((loopInv q.c) * (loopInv q.b))))) = ((q.c *
      (q.a * q.b)) * (q.a * q.d)) :=
  (s80 q (q.a * (q.b * (q.a * q.b))) ((loopInv q.c) * (loopInv q.b))).symm.trans (s777 q)

private theorem s779 :
    (q.c * ((q.a * (q.b * (q.a * q.b))) * (loopInv q.b))) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * ((q.a * (q.b * (q.a * q.b))) * slot)))
      (mul_loopInv_cancel_left q.c (loopInv q.b))).symm.trans (s778 q)

private theorem s780 :
    (q.c * ((q.a * q.b) * ((q.a * q.b) * (loopInv q.b)))) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * slot)) (s175 q (q.a * q.b) q.a q.b)).symm.trans (s779 q)

private theorem s781 :
    (q.c * ((q.a * q.b) * q.a)) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * ((q.a * q.b) * slot))) (mul_loopInv_cancel_right q.a
      q.b)).symm.trans (s780 q)

private theorem s782 :
    (q.c * (q.a * (q.b * q.a))) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * slot)) (MoufangLoop.flexible q.a q.b)).symm.trans (s781 q)

private theorem s783 :
    (((loopInv ((loopInv q.c) * (loopInv q.b))) * (q.c * (q.a * q.b))) * ((loopInv q.c) *
      (loopInv q.b))) = ((loopInv ((loopInv q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  ((s151 q (q.c * (q.a * q.b)) ((loopInv q.c) * (loopInv q.b))).symm).trans (congrArg (fun slot :
      L => ((loopInv ((loopInv q.c) * (loopInv q.b))) * slot)) (s721 q))

private theorem s784 :
    ((((loopInv (loopInv q.b)) * (loopInv (loopInv q.c))) * (q.c * (q.a * q.b))) * ((loopInv q.c)
      * (loopInv q.b))) = ((loopInv ((loopInv q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((slot * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))))
      (loopInv_mul_rev (loopInv q.c) (loopInv q.b))).symm.trans (s783 q)

private theorem s785 :
    (((q.b * (loopInv (loopInv q.c))) * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))) =
      ((loopInv ((loopInv q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (((slot * (loopInv (loopInv q.c))) * (q.c * (q.a * q.b))) *
      ((loopInv q.c) * (loopInv q.b)))) (loopInv_loopInv q.b)).symm.trans (s784 q)

private theorem s786 :
    (((q.b * q.c) * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv ((loopInv
      q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (((q.b * slot) * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv
      q.b)))) (loopInv_loopInv q.c)).symm.trans (s785 q)

private theorem s787 :
    (((q.c * q.b) * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv ((loopInv
      q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((slot * (q.c * (q.a * q.b))) * ((loopInv q.c) * (loopInv q.b))))
      (q.comm q.b).symm).symm.trans (s786 q)

private theorem s788 :
    ((q.c * (q.c * (q.b * (q.a * q.b)))) * ((loopInv q.c) * (loopInv q.b))) = ((loopInv ((loopInv
      q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.c) * (loopInv q.b)))) ((s1 q q.b (q.a *
      q.b)).symm)).symm.trans (s787 q)

private theorem s789 :
    (q.c * ((q.b * (q.a * q.b)) * (q.c * ((loopInv q.c) * (loopInv q.b))))) = ((loopInv ((loopInv
      q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (s80 q (q.b * (q.a * q.b)) ((loopInv q.c) * (loopInv q.b))).symm.trans (s788 q)

private theorem s790 :
    (q.c * ((q.b * (q.a * q.b)) * (loopInv q.b))) = ((loopInv ((loopInv q.c) * (loopInv q.b))) *
      (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * ((q.b * (q.a * q.b)) * slot))) (mul_loopInv_cancel_left q.c
      (loopInv q.b))).symm.trans (s789 q)

private theorem s791 :
    (q.c * (q.b * ((q.a * q.b) * (loopInv q.b)))) = ((loopInv ((loopInv q.c) * (loopInv q.b))) *
      (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * slot)) ((s160 q q.b (q.a * q.b)).symm)).symm.trans (s790 q)

private theorem s792 :
    (q.c * (q.b * q.a)) = ((loopInv ((loopInv q.c) * (loopInv q.b))) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (q.c * (q.b * slot))) (mul_loopInv_cancel_right q.a q.b)).symm.trans
      (s791 q)

private theorem s793 :
    (q.c * (q.b * q.a)) = (((loopInv (loopInv q.b)) * (loopInv (loopInv q.c))) * (q.a * q.d)) :=
  (s792 q).trans (congrArg (fun slot : L => (slot * (q.a * q.d))) (loopInv_mul_rev (loopInv q.c)
      (loopInv q.b)))

private theorem s794 :
    (q.c * (q.b * q.a)) = ((q.b * (loopInv (loopInv q.c))) * (q.a * q.d)) :=
  (s793 q).trans (congrArg (fun slot : L => ((slot * (loopInv (loopInv q.c))) * (q.a * q.d)))
      (loopInv_loopInv q.b))

private theorem s795 :
    (q.c * (q.b * q.a)) = ((q.b * q.c) * (q.a * q.d)) :=
  (s794 q).trans (congrArg (fun slot : L => ((q.b * slot) * (q.a * q.d))) (loopInv_loopInv q.c))

private theorem s796 :
    (q.c * (q.b * q.a)) = ((q.c * q.b) * (q.a * q.d)) :=
  (s795 q).trans (congrArg (fun slot : L => (slot * (q.a * q.d))) (q.comm q.b).symm)

private theorem s797 :
    (q.c * (q.b * q.a)) = (q.b * (q.c * (q.a * (q.d * q.d)))) :=
  (s796 q).trans ((s772 q).symm)

private theorem s798 :
    ((q.a * q.d) * (q.c * (q.b * q.a))) = ((q.c * (q.a * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((q.a * q.d) * slot)) ((s797 q).symm)).symm.trans (s773 q)

private theorem s799 :
    ((q.a * q.d) * (q.c * (q.b * q.a))) = (q.c * (q.a * (q.b * q.a))) :=
  (s798 q).trans ((s782 q).symm)

private theorem s800 :
    ((q.c * q.b) * (q.a * q.d)) = (q.c * (q.b * q.a)) :=
  ((s772 q).symm).trans ((s797 q).symm)

private theorem s801 :
    ((loopInv q.a) * ((q.a * q.d) * (q.c * (q.b * q.a)))) = ((q.d * (q.c * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * ((q.a * q.d) * slot))) (s800 q)).symm.trans ((s10 q
      q.a q.d (q.c * q.b)).symm)

private theorem s802 :
    ((loopInv q.a) * (q.c * (q.a * (q.b * q.a)))) = ((q.d * (q.c * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s799 q)).symm.trans (s801 q)

private theorem s803 :
    ((q.a * q.c) * ((loopInv q.a) * (q.b * q.a))) = ((q.d * (q.c * q.b)) * (q.a * q.d)) :=
  ((s304 q q.a (q.b * q.a)).symm).symm.trans (s802 q)

private theorem s804 :
    ((q.c * q.a) * ((loopInv q.a) * (q.b * q.a))) = ((q.d * (q.c * q.b)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => (slot * ((loopInv q.a) * (q.b * q.a)))) (q.comm
      q.a).symm).symm.trans (s803 q)

private theorem s805 :
    ((loopInv q.d) * (q.d * ((q.a * q.b) * q.d))) = ((q.a * q.d) * q.b) :=
  (congrArg (fun slot : L => ((loopInv q.d) * slot)) (s747 q)).symm.trans
      (loopInv_mul_cancel_left q.d ((q.a * q.d) * q.b))

private theorem s806 :
    ((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) * (q.d * ((q.a *
      q.b) * q.d))) = ((q.a * q.d) * q.b) :=
  (congrArg (fun slot : L => (slot * (q.d * ((q.a * q.b) * q.d)))) ((s219 q).symm)).symm.trans
      (s805 q)

private theorem s807 :
    ((q.a * q.b) * q.d) = ((q.a * q.d) * q.b) :=
  (s447 q ((q.a * q.b) * q.d)).symm.trans (s806 q)

private theorem s808 :
    (((q.a * q.b) * q.d) * (loopInv q.b)) = (q.a * q.d) :=
  (congrArg (fun slot : L => (slot * (loopInv q.b))) ((s807 q).symm)).symm.trans
      (mul_loopInv_cancel_right (q.a * q.d) q.b)

private theorem s809 :
    (((q.a * q.b) * q.d) * (q.d * q.d)) = ((q.a * (q.d * (q.b * q.d))) * q.d) :=
  (congrArg (fun slot : L => (slot * (q.d * q.d))) ((s807 q).symm)).symm.trans ((s28 q q.a q.b
      q.d).symm)

private theorem s810 :
    ((q.a * q.b) * (q.d * (q.d * q.d))) = ((q.a * (q.d * (q.b * q.d))) * q.d) :=
  (s27 q (q.a * q.b) q.d).symm.trans (s809 q)

private theorem s811 :
    ((q.a * (q.d * q.d)) * q.b) = ((q.a * q.d) * ((loopInv q.a) * ((q.a * q.b) * q.d))) :=
  (s68 q q.a q.d q.b).trans (congrArg (fun slot : L => ((q.a * q.d) * ((loopInv q.a) * slot)))
      ((s807 q).symm))

private theorem s812 :
    ((q.a * (q.d * q.d)) * q.b) = (q.a * (q.d * (q.b * q.d))) :=
  (s811 q).trans (s360 q q.a q.d q.b)

private theorem s813 :
    ((loopInv q.a) * ((q.a * q.b) * q.d)) = ((q.d * (loopInv q.a)) * (q.a * q.b)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) ((s807 q).symm)).symm.trans (s335 q q.d q.b
      q.a)

private theorem s814 :
    ((q.a * q.d) * q.d) = ((q.a * q.b) * (q.d * ((loopInv q.b) * q.d))) :=
  (congrArg (fun slot : L => (slot * q.d)) (s808 q)).symm.trans (MoufangLoop.moufang_right q.d
      (loopInv q.b) (q.a * q.b))

private theorem s815 :
    (q.a * (q.d * q.d)) = ((q.a * q.b) * (q.d * ((loopInv q.b) * q.d))) :=
  (rightAlt q q.a q.d).symm.trans (s814 q)

private theorem s816 :
    ((loopInv q.a) * ((q.c * q.a) * q.b)) = (q.d * ((q.c * q.b) * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) ((s751 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.a (q.d * ((q.c * q.b) * q.d)))

private theorem s817 :
    (q.a * (q.c * ((loopInv q.a) * q.b))) = (q.d * ((q.c * q.b) * q.d)) :=
  ((s367 q q.a q.b).symm).symm.trans (s816 q)

private theorem s818 :
    ((q.b * q.a) * (q.c * (loopInv q.a))) = (q.d * ((q.c * q.b) * q.d)) :=
  (s386 q).symm.trans (s817 q)

private theorem s819 :
    ((loopInv q.c) * (q.d * ((q.c * q.b) * q.d))) = (q.d * (q.b * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) (s818 q)).symm.trans (s678 q)

private theorem s820 :
    ((q.d * ((q.c * q.b) * q.d)) * (loopInv q.c)) = (q.d * (q.b * q.d)) :=
  (s105 q (q.d * ((q.c * q.b) * q.d))).symm.trans (s819 q)

private theorem s821 :
    (q.d * ((q.c * q.b) * (q.d * (loopInv q.c)))) = (q.d * (q.b * q.d)) :=
  (s3 q q.d (q.c * q.b) (loopInv q.c)).symm.trans (s820 q)

private theorem s822 :
    (((q.c * q.a) * q.b) * (loopInv (q.c * q.b))) = (q.a * (q.d * q.d)) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.c * q.b)))) (s756 q)).symm.trans
      (mul_loopInv_cancel_right (q.a * (q.d * q.d)) (q.c * q.b))

private theorem s823 :
    (((q.c * q.a) * q.b) * ((loopInv q.b) * (loopInv q.c))) = (q.a * (q.d * q.d)) :=
  (congrArg (fun slot : L => (((q.c * q.a) * q.b) * slot)) (loopInv_mul_rev q.c q.b)).symm.trans
      (s822 q)

private theorem s824 :
    (((q.c * q.a) * q.b) * ((loopInv q.c) * (loopInv q.b))) = (q.a * (q.d * q.d)) :=
  (congrArg (fun slot : L => (((q.c * q.a) * q.b) * slot)) (s105 q (loopInv
      q.b)).symm).symm.trans (s823 q)

private theorem s825 :
    (q.c * ((q.a * q.b) * ((loopInv q.c) * (loopInv q.b)))) = (q.a * (q.d * q.d)) :=
  (s412 q q.c q.a q.b).symm.trans (s824 q)

private theorem s826 :
    (((q.c * q.a) * q.b) * (loopInv q.b)) = (((q.a * (q.d * q.d)) * q.b) * ((loopInv q.b) * q.c)) :=
  (congrArg (fun slot : L => (slot * (loopInv q.b))) (s756 q)).symm.trans (s188 q q.c (q.a * (q.d
      * q.d)) q.b)

private theorem s827 :
    (q.c * q.a) = (((q.a * (q.d * q.d)) * q.b) * ((loopInv q.b) * q.c)) :=
  (mul_loopInv_cancel_right (q.c * q.a) q.b).symm.trans (s826 q)

private theorem s828 :
    (q.c * q.a) = ((q.a * (q.d * (q.b * q.d))) * ((loopInv q.b) * q.c)) :=
  (s827 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.b) * q.c))) (s812 q))

private theorem s829 :
    (q.c * q.a) = ((q.a * (q.d * (q.b * q.d))) * (q.c * (loopInv q.b))) :=
  (s828 q).trans (congrArg (fun slot : L => ((q.a * (q.d * (q.b * q.d))) * slot)) (q.comm
      (loopInv q.b)).symm)

private theorem s830 :
    ((q.a * (q.d * q.d)) * (q.d * (loopInv q.a))) = (1 : L) :=
  (congrArg (fun slot : L => (slot * (q.d * (loopInv q.a)))) (s825 q)).symm.trans (s647 q)

private theorem s831 :
    ((q.a * q.d) * (q.d * (q.d * (loopInv q.a)))) = (1 : L) :=
  (s438 q q.a q.d).symm.trans (s830 q)

private theorem s832 :
    ((loopInv q.a) * (1 : L)) = ((q.d * (loopInv q.a)) * (q.a * (q.d * (q.d * (loopInv q.a))))) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s831 q)).symm.trans (s335 q q.d (q.d * (q.d
      * (loopInv q.a))) q.a)

private theorem s833 :
    (loopInv q.a) = ((q.d * (loopInv q.a)) * (q.a * (q.d * (q.d * (loopInv q.a))))) :=
  (Loop.mul_one (loopInv q.a)).symm.trans (s832 q)

private theorem s834 :
    (loopInv q.a) = (q.d * (q.d * (q.d * (loopInv q.a)))) :=
  (s833 q).trans (s384 q q.d q.a)

private theorem s835 :
    ((loopInv q.a) * (loopInv (loopInv q.a))) = (q.d * (q.d * q.d)) :=
  (congrArg (fun slot : L => (slot * (loopInv (loopInv q.a)))) ((s834 q).symm)).symm.trans (s71 q
      q.d q.d (loopInv q.a))

private theorem s836 :
    ((loopInv q.a) * q.a) = (q.d * (q.d * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (loopInv_loopInv q.a)).symm.trans (s835 q)

private theorem s837 :
    (1 : L) = (q.d * (q.d * q.d)) :=
  (s5 q q.a).symm.trans (s836 q)

private theorem s838 :
    ((q.a * (q.d * (q.b * q.d))) * q.d) = ((q.a * q.b) * (1 : L)) :=
  ((s810 q).symm).trans (congrArg (fun slot : L => ((q.a * q.b) * slot)) ((s837 q).symm))

private theorem s839 :
    ((q.a * (q.d * (q.b * q.d))) * q.d) = (q.a * q.b) :=
  (s838 q).trans (Loop.mul_one (q.a * q.b))

private theorem s840 :
    ((loopInv q.d) * (1 : L)) = (q.d * q.d) :=
  (congrArg (fun slot : L => ((loopInv q.d) * slot)) ((s837 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.d (q.d * q.d))

private theorem s841 :
    ((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) * (1 : L)) = (q.d
      * q.d) :=
  (congrArg (fun slot : L => (slot * (1 : L))) ((s219 q).symm)).symm.trans (s840 q)

private theorem s842 :
    (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) = (q.d * q.d) :=
  (Loop.mul_one (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a *
      q.b)))).symm.trans (s841 q)

private theorem s843 (v102 : L) :
    ((1 : L) * v102) = (q.d * (q.d * (q.d * v102))) :=
  (congrArg (fun slot : L => (slot * v102)) ((s837 q).symm)).symm.trans (s3 q q.d q.d v102)

private theorem s844 (v0 : L) :
    v0 = (q.d * (q.d * (q.d * v0))) :=
  (Loop.one_mul v0).symm.trans (s843 q v0)

private theorem s845 (v102 v103 : L) :
    (((loopInv (q.d * q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v102)))) *
      ((v102 * ((q.d * q.d) * (1 : L))) * v103)) = v103 :=
  (congrArg (fun slot : L => (((loopInv (q.d * q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) *
      (loopInv v102)))) * ((v102 * ((q.d * q.d) * slot)) * v103))) ((s837 q).symm)).symm.trans
      (s110 q (q.d * q.d) q.d v102 v103)

private theorem s846 (v0 v1 : L) :
    ((((loopInv q.d) * (loopInv q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0))))
      * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((slot * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (loopInv_mul_rev q.d q.d)).symm.trans (s845 q v0
      v1)

private theorem s847 (v0 v1 : L) :
    ((((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) * (loopInv q.d))
      * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 :
      L))) * v1)) = v1 :=
  (congrArg (fun slot : L => (((slot * (loopInv q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) *
      (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s219 q).symm)).symm.trans (s846
      q v0 v1)

private theorem s848 (v0 v1 : L) :
    ((((q.d * q.d) * (loopInv q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => (((slot * (loopInv q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) *
      (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (s842 q)).symm.trans (s847 q v0
      v1)

private theorem s849 (v0 v1 : L) :
    ((((q.d * q.d) * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b)))) *
      ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L)))
      * v1)) = v1 :=
  (congrArg (fun slot : L => ((((q.d * q.d) * slot) * ((loopInv q.d) * ((loopInv (q.d * q.d)) *
      (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s219 q).symm)).symm.trans (s848
      q v0 v1)

private theorem s850 (v0 v1 : L) :
    ((((q.d * q.d) * (q.d * q.d)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((((q.d * q.d) * slot) * ((loopInv q.d) * ((loopInv (q.d * q.d)) *
      (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (s842 q)).symm.trans (s849 q v0
      v1)

private theorem s851 (v0 v1 : L) :
    (((q.d * (q.d * (q.d * q.d))) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((slot * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (leftAlt q q.d (q.d * q.d))).symm.trans (s850 q v0
      v1)

private theorem s852 (v0 v1 : L) :
    (((q.d * (1 : L)) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d
      * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => (((q.d * slot) * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv
      v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s837 q).symm)).symm.trans (s851 q v0 v1)

private theorem s853 (v0 v1 : L) :
    ((q.d * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1
      : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((slot * ((loopInv q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (Loop.mul_one q.d)).symm.trans (s852 q v0 v1)

private theorem s854 (v0 v1 : L) :
    ((q.d * ((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a * q.b))) *
      ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * (slot * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 *
      ((q.d * q.d) * (1 : L))) * v1))) ((s219 q).symm)).symm.trans (s853 q v0 v1)

private theorem s855 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 :
      L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * (slot * ((loopInv (q.d * q.d)) * (loopInv v0)))) * ((v0 *
      ((q.d * q.d) * (1 : L))) * v1))) (s842 q)).symm.trans (s854 q v0 v1)

private theorem s856 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (((loopInv q.d) * (loopInv q.d)) * (loopInv v0)))) * ((v0 * ((q.d *
      q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * (slot * (loopInv v0)))) * ((v0 * ((q.d * q.d)
      * (1 : L))) * v1))) (loopInv_mul_rev q.d q.d)).symm.trans (s855 q v0 v1)

private theorem s857 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (((((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) * (q.c * (q.a *
      q.b))) * (loopInv q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * ((slot * (loopInv q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s219 q).symm)).symm.trans (s856 q v0 v1)

private theorem s858 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (((q.d * q.d) * (loopInv q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d)
      * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * ((slot * (loopInv q.d)) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (s842 q)).symm.trans (s857 q v0 v1)

private theorem s859 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (((q.d * q.d) * (((loopInv q.b) * ((loopInv q.c) * (loopInv q.a))) *
      (q.c * (q.a * q.b)))) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * (((q.d * q.d) * slot) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s219 q).symm)).symm.trans (s858 q v0 v1)

private theorem s860 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (((q.d * q.d) * (q.d * q.d)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) *
      (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * (((q.d * q.d) * slot) * (loopInv v0)))) *
      ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (s842 q)).symm.trans (s859 q v0 v1)

private theorem s861 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * ((q.d * (q.d * (q.d * q.d))) * (loopInv v0)))) * ((v0 * ((q.d * q.d) *
      (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * (slot * (loopInv v0)))) * ((v0 * ((q.d * q.d)
      * (1 : L))) * v1))) (leftAlt q q.d (q.d * q.d))).symm.trans (s860 q v0 v1)

private theorem s862 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * ((q.d * (1 : L)) * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) *
      v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * ((q.d * slot) * (loopInv v0)))) * ((v0 *
      ((q.d * q.d) * (1 : L))) * v1))) ((s837 q).symm)).symm.trans (s861 q v0 v1)

private theorem s863 (v0 v1 : L) :
    ((q.d * ((q.d * q.d) * (q.d * (loopInv v0)))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * ((q.d * q.d) * (slot * (loopInv v0)))) * ((v0 * ((q.d * q.d)
      * (1 : L))) * v1))) (Loop.mul_one q.d)).symm.trans (s862 q v0 v1)

private theorem s864 (v0 v1 : L) :
    ((q.d * (q.d * (q.d * (q.d * (loopInv v0))))) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * slot) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) (leftAlt q
      q.d (q.d * (loopInv v0)))).symm.trans (s863 q v0 v1)

private theorem s865 (v0 v1 : L) :
    ((q.d * (loopInv v0)) * ((v0 * ((q.d * q.d) * (1 : L))) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * slot) * ((v0 * ((q.d * q.d) * (1 : L))) * v1))) ((s844 q
      (loopInv v0)).symm)).symm.trans (s864 q v0 v1)

private theorem s866 (v0 v1 : L) :
    ((q.d * (loopInv v0)) * ((v0 * (q.d * q.d)) * v1)) = v1 :=
  (congrArg (fun slot : L => ((q.d * (loopInv v0)) * ((v0 * slot) * v1))) (Loop.mul_one (q.d *
      q.d))).symm.trans (s865 q v0 v1)

private theorem s867 :
    (loopInv q.d) = (q.d * q.d) :=
  ((s219 q).symm).trans (s842 q)

private theorem s868 (v101 : L) :
    (q.d * (q.d * (q.c * ((q.d * q.d) * v101)))) = ((q.d * q.c) * v101) :=
  (congrArg (fun slot : L => (q.d * (q.d * (q.c * (slot * v101))))) (s867 q)).symm.trans ((s56 q
      v101 q.d).symm)

private theorem s869 (v0 : L) :
    (q.d * (q.d * (q.c * (q.d * (q.d * v0))))) = ((q.d * q.c) * v0) :=
  (congrArg (fun slot : L => (q.d * (q.d * (q.c * slot)))) (leftAlt q q.d v0)).symm.trans (s868 q
      v0)

private theorem s870 (v0 : L) :
    (q.d * (q.d * (q.c * (q.d * (q.d * v0))))) = ((q.c * q.d) * v0) :=
  (s869 q v0).trans (congrArg (fun slot : L => (slot * v0)) (q.comm q.d).symm)

private theorem s871 (v100 : L) :
    ((q.c * v100) * q.d) = (q.d * (q.c * ((q.d * q.d) * (v100 * q.d)))) :=
  (s334 q v100 q.d).trans (congrArg (fun slot : L => (q.d * (q.c * (slot * (v100 * q.d))))) (s867
      q))

private theorem s872 (v0 : L) :
    ((q.c * v0) * q.d) = (q.d * (q.c * (q.d * (q.d * (v0 * q.d))))) :=
  (s871 q v0).trans (congrArg (fun slot : L => (q.d * (q.c * slot))) (leftAlt q q.d (v0 * q.d)))

private theorem s873 :
    ((q.b * q.a) * (q.c * (loopInv q.a))) = (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d)))))) :=
  (s818 q).trans (congrArg (fun slot : L => (q.d * slot)) (s872 q q.b))

private theorem s874 :
    ((q.d * (loopInv q.a)) * (q.a * q.b)) = (q.d * ((q.d * (q.b * q.d)) * q.d)) :=
  (congrArg (fun slot : L => ((q.d * (loopInv q.a)) * slot)) (s839 q)).symm.trans (s90 q q.a (q.d
      * (q.b * q.d)) q.d)

private theorem s875 :
    ((loopInv q.a) * ((q.a * q.b) * q.d)) = (q.d * ((q.d * (q.b * q.d)) * q.d)) :=
  ((s813 q).symm).symm.trans (s874 q)

private theorem s876 :
    ((loopInv q.a) * ((q.a * q.b) * q.d)) = (q.d * (q.d * ((q.b * q.d) * q.d))) :=
  (s875 q).trans (congrArg (fun slot : L => (q.d * slot)) (MoufangLoop.flexible q.d (q.b * q.d)))

private theorem s877 :
    ((loopInv q.a) * ((q.a * q.b) * q.d)) = (q.d * (q.d * (q.b * (q.d * q.d)))) :=
  (s876 q).trans (congrArg (fun slot : L => (q.d * (q.d * slot))) (rightAlt q q.b q.d))

private theorem s878 :
    ((loopInv q.a) * (q.a * q.b)) = (((q.d * (q.b * q.d)) * (loopInv q.a)) * (q.a * q.d)) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s839 q)).symm.trans (s335 q (q.d * (q.b *
      q.d)) q.d q.a)

private theorem s879 :
    q.b = (((q.d * (q.b * q.d)) * (loopInv q.a)) * (q.a * q.d)) :=
  (loopInv_mul_cancel_left q.a q.b).symm.trans (s878 q)

private theorem s880 :
    q.b = ((q.d * (q.b * (q.d * (loopInv q.a)))) * (q.a * q.d)) :=
  (s879 q).trans (congrArg (fun slot : L => (slot * (q.a * q.d))) (s3 q q.d q.b (loopInv q.a)))

private theorem s881 :
    ((q.d * (loopInv q.a)) * (q.a * q.b)) = (q.d * (q.d * (q.b * (q.d * q.d)))) :=
  ((s813 q).symm).trans (s877 q)

private theorem s882 (v2 v100 : L) :
    ((q.d * (loopInv v100)) * ((v100 * ((q.d * q.d) * (q.d * q.d))) * v2)) = ((loopInv v100) *
      ((v100 * (q.d * q.d)) * v2)) :=
  (congrArg (fun slot : L => ((q.d * (loopInv v100)) * slot)) (s68 q v100 (q.d * q.d)
      v2).symm).symm.trans (s866 q v100 ((loopInv v100) * ((v100 * (q.d * q.d)) * v2)))

private theorem s883 (v0 v1 : L) :
    ((q.d * (loopInv v0)) * ((v0 * (q.d * (q.d * (q.d * q.d)))) * v1)) = ((loopInv v0) * ((v0 *
      (q.d * q.d)) * v1)) :=
  (congrArg (fun slot : L => ((q.d * (loopInv v0)) * ((v0 * slot) * v1))) (leftAlt q q.d (q.d *
      q.d))).symm.trans (s882 q v1 v0)

private theorem s884 (v0 v1 : L) :
    ((q.d * (loopInv v0)) * ((v0 * (q.d * (1 : L))) * v1)) = ((loopInv v0) * ((v0 * (q.d * q.d))
      * v1)) :=
  (congrArg (fun slot : L => ((q.d * (loopInv v0)) * ((v0 * (q.d * slot)) * v1))) ((s837
      q).symm)).symm.trans (s883 q v0 v1)

private theorem s885 (v0 v1 : L) :
    ((q.d * (loopInv v0)) * ((v0 * q.d) * v1)) = ((loopInv v0) * ((v0 * (q.d * q.d)) * v1)) :=
  (congrArg (fun slot : L => ((q.d * (loopInv v0)) * ((v0 * slot) * v1))) (Loop.mul_one
      q.d)).symm.trans (s884 q v0 v1)

private theorem s886 :
    (q.b * (loopInv (q.a * q.d))) = (q.d * (q.b * (q.d * (loopInv q.a)))) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.a * q.d)))) ((s880 q).symm)).symm.trans
      (mul_loopInv_cancel_right (q.d * (q.b * (q.d * (loopInv q.a)))) (q.a * q.d))

private theorem s887 :
    (q.b * ((loopInv q.d) * (loopInv q.a))) = (q.d * (q.b * (q.d * (loopInv q.a)))) :=
  (congrArg (fun slot : L => (q.b * slot)) (loopInv_mul_rev q.a q.d)).symm.trans (s886 q)

private theorem s888 :
    (q.b * ((q.d * q.d) * (loopInv q.a))) = (q.d * (q.b * (q.d * (loopInv q.a)))) :=
  (congrArg (fun slot : L => (q.b * (slot * (loopInv q.a)))) (s867 q)).symm.trans (s887 q)

private theorem s889 :
    (q.b * (q.d * (q.d * (loopInv q.a)))) = (q.d * (q.b * (q.d * (loopInv q.a)))) :=
  (congrArg (fun slot : L => (q.b * slot)) (leftAlt q q.d (loopInv q.a))).symm.trans (s888 q)

private theorem s890 :
    (q.b * (loopInv q.a)) = (q.d * (q.b * (q.d * ((loopInv q.a) * ((q.a * q.d) * (loopInv
      q.a)))))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.a))) ((s880 q).symm)).symm.trans (s76 q q.d q.b
      (loopInv q.a) (q.a * q.d))

private theorem s891 :
    (q.b * (loopInv q.a)) = (q.d * (q.b * (q.d * ((loopInv q.a) * (q.a * (q.d * (loopInv
      q.a))))))) :=
  (s890 q).trans (congrArg (fun slot : L => (q.d * (q.b * (q.d * ((loopInv q.a) * slot)))))
      ((s160 q q.a q.d).symm))

private theorem s892 :
    (q.b * (loopInv q.a)) = (q.d * (q.b * (q.d * (q.d * (loopInv q.a))))) :=
  (s891 q).trans (congrArg (fun slot : L => (q.d * (q.b * (q.d * slot))))
      (loopInv_mul_cancel_left q.a (q.d * (loopInv q.a))))

private theorem s893 :
    ((q.a * q.d) * (((loopInv q.d) * (q.d * (q.b * (q.d * (loopInv q.a))))) * (q.a * q.d))) =
      (q.a * q.b) :=
  ((s92 q q.a q.d (q.d * (q.b * (q.d * (loopInv q.a))))).symm).trans (congrArg (fun slot : L =>
      (q.a * slot)) ((s880 q).symm))

private theorem s894 :
    ((q.a * q.d) * (((q.d * q.d) * (q.d * (q.b * (q.d * (loopInv q.a))))) * (q.a * q.d))) = (q.a
      * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.d) * ((slot * (q.d * (q.b * (q.d * (loopInv q.a))))) *
      (q.a * q.d)))) (s867 q)).symm.trans (s893 q)

private theorem s895 :
    ((q.a * q.d) * (((q.d * q.d) * (q.b * (q.d * (q.d * (loopInv q.a))))) * (q.a * q.d))) = (q.a
      * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.d) * (((q.d * q.d) * slot) * (q.a * q.d)))) ((s889
      q).symm)).symm.trans (s894 q)

private theorem s896 :
    ((q.a * q.d) * ((q.d * (q.d * (q.b * (q.d * (q.d * (loopInv q.a)))))) * (q.a * q.d))) = (q.a
      * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.d) * (slot * (q.a * q.d)))) (leftAlt q q.d (q.b * (q.d *
      (q.d * (loopInv q.a)))))).symm.trans (s895 q)

private theorem s897 :
    ((q.a * q.d) * ((q.d * (q.b * (loopInv q.a))) * (q.a * q.d))) = (q.a * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.d) * ((q.d * slot) * (q.a * q.d)))) ((s892
      q).symm)).symm.trans (s896 q)

private theorem s898 :
    ((q.a * q.d) * (q.d * (q.b * q.d))) = (q.a * q.b) :=
  (congrArg (fun slot : L => ((q.a * q.d) * slot)) (s95 q q.b q.d q.a)).symm.trans (s897 q)

private theorem s899 :
    (((q.d * (q.b * q.d)) * (loopInv q.a)) * (q.a * q.b)) = ((q.d * (q.b * q.d)) * (q.d * (q.d *
      (q.b * q.d)))) :=
  (congrArg (fun slot : L => (((q.d * (q.b * q.d)) * (loopInv q.a)) * slot)) (s898 q)).symm.trans
      (s90 q q.a q.d (q.d * (q.b * q.d)))

private theorem s900 :
    ((q.d * (q.b * (q.d * (loopInv q.a)))) * (q.a * q.b)) = ((q.d * (q.b * q.d)) * (q.d * (q.d *
      (q.b * q.d)))) :=
  (congrArg (fun slot : L => (slot * (q.a * q.b))) (s3 q q.d q.b (loopInv q.a))).symm.trans (s899 q)

private theorem s901 :
    ((q.b * (q.d * (q.d * (loopInv q.a)))) * (q.a * q.b)) = ((q.d * (q.b * q.d)) * (q.d * (q.d *
      (q.b * q.d)))) :=
  (congrArg (fun slot : L => (slot * (q.a * q.b))) ((s889 q).symm)).symm.trans (s900 q)

private theorem s902 :
    (q.b * (q.d * (q.d * q.b))) = ((q.d * (q.b * q.d)) * (q.d * (q.d * (q.b * q.d)))) :=
  (s172 q q.b q.d q.a).symm.trans (s901 q)

private theorem s903 :
    (q.b * (q.d * (q.d * q.b))) = (q.d * ((q.b * q.d) * (q.d * (q.d * (q.b * q.d))))) :=
  (s902 q).trans ((s21 q q.d (q.b * q.d)).symm)

private theorem s904 :
    (q.b * (q.d * (q.d * q.b))) = (q.d * (q.b * (q.d * (q.d * (q.d * (q.b * q.d)))))) :=
  (s903 q).trans (congrArg (fun slot : L => (q.d * slot)) ((s246 q q.b q.d).symm))

private theorem s905 :
    (q.b * (q.d * (q.d * q.b))) = (q.d * (q.b * (q.b * q.d))) :=
  (s904 q).trans (congrArg (fun slot : L => (q.d * (q.b * slot))) ((s844 q (q.b * q.d)).symm))

private theorem s906 :
    ((loopInv q.a) * (q.a * q.b)) = ((q.d * (loopInv q.a)) * (q.a * (q.d * (q.b * q.d)))) :=
  (congrArg (fun slot : L => ((loopInv q.a) * slot)) (s898 q)).symm.trans (s335 q q.d (q.d * (q.b
      * q.d)) q.a)

private theorem s907 :
    q.b = ((q.d * (loopInv q.a)) * (q.a * (q.d * (q.b * q.d)))) :=
  (loopInv_mul_cancel_left q.a q.b).symm.trans (s906 q)

private theorem s908 :
    (q.b * (q.d * (loopInv q.a))) = ((q.d * (loopInv q.a)) * ((q.a * (q.d * (q.b * q.d))) * (q.d
      * (loopInv q.a)))) :=
  (congrArg (fun slot : L => (slot * (q.d * (loopInv q.a)))) ((s907 q).symm)).symm.trans
      (MoufangLoop.flexible (q.d * (loopInv q.a)) (q.a * (q.d * (q.b * q.d))))

private theorem s909 :
    (q.b * (q.d * (loopInv q.a))) = (q.d * ((q.d * (q.b * q.d)) * (q.d * (loopInv q.a)))) :=
  (s908 q).trans ((s94 q q.d q.a (q.d * (q.b * q.d))).symm)

private theorem s910 :
    (q.b * (q.d * (loopInv q.a))) = (q.d * (q.d * (q.b * (q.d * (q.d * (loopInv q.a)))))) :=
  (s909 q).trans (congrArg (fun slot : L => (q.d * slot)) (s3 q q.d q.b (q.d * (loopInv q.a))))

private theorem s911 :
    (q.b * (q.d * (loopInv q.a))) = (q.d * (q.b * (loopInv q.a))) :=
  (s910 q).trans (congrArg (fun slot : L => (q.d * slot)) ((s892 q).symm))

private theorem s912 :
    ((q.b * (q.d * (loopInv q.a))) * (loopInv (loopInv q.a))) = ((q.d * (loopInv q.a)) *
      ((loopInv (loopInv q.a)) * q.b)) :=
  (congrArg (fun slot : L => (slot * (loopInv (loopInv q.a)))) ((s911 q).symm)).symm.trans (s188
      q q.b q.d (loopInv q.a))

private theorem s913 :
    ((q.b * (q.d * (loopInv q.a))) * q.a) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.d * (loopInv q.a))) * slot)) (loopInv_loopInv
      q.a)).symm.trans (s912 q)

private theorem s914 :
    ((q.b * (loopInv q.a)) * (q.a * q.d)) = ((q.d * (loopInv q.a)) * ((loopInv (loopInv q.a)) *
      q.b)) :=
  ((s193 q q.d q.b q.a).symm).symm.trans (s913 q)

private theorem s915 :
    ((q.b * (loopInv q.a)) * (q.a * q.d)) = ((q.d * (loopInv q.a)) * (q.a * q.b)) :=
  (s914 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.a)) * (slot * q.b)))
      (loopInv_loopInv q.a))

private theorem s916 :
    ((q.b * (loopInv q.a)) * (q.a * q.d)) = (q.d * (q.d * (q.b * (q.d * q.d)))) :=
  (s915 q).trans (s881 q)

private theorem s917 :
    ((q.c * q.b) * (q.a * (q.d * q.d))) = (q.b * ((q.a * (q.d * (q.b * q.d))) * (q.c * (loopInv
      q.b)))) :=
  (s287 q q.b (q.a * (q.d * q.d))).trans (congrArg (fun slot : L => (q.b * (slot * (q.c *
      (loopInv q.b))))) (s812 q))

private theorem s918 :
    ((q.c * q.b) * (q.a * (q.d * q.d))) = (q.b * (q.c * q.a)) :=
  (s917 q).trans (congrArg (fun slot : L => (q.b * slot)) ((s829 q).symm))

private theorem s919 :
    ((q.d * (q.b * (q.b * q.d))) * (loopInv (q.d * (q.d * q.b)))) = q.b :=
  (congrArg (fun slot : L => (slot * (loopInv (q.d * (q.d * q.b))))) (s905 q)).symm.trans
      (mul_loopInv_cancel_right q.b (q.d * (q.d * q.b)))

private theorem s920 :
    ((q.d * (q.b * (q.b * q.d))) * ((loopInv (q.d * q.b)) * (loopInv q.d))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * slot)) (loopInv_mul_rev q.d (q.d *
      q.b))).symm.trans (s919 q)

private theorem s921 :
    ((q.d * (q.b * (q.b * q.d))) * (((loopInv q.b) * (loopInv q.d)) * (loopInv q.d))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * (slot * (loopInv q.d))))
      (loopInv_mul_rev q.d q.b)).symm.trans (s920 q)

private theorem s922 :
    ((q.d * (q.b * (q.b * q.d))) * (((loopInv q.b) * (q.d * q.d)) * (loopInv q.d))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * (((loopInv q.b) * slot) * (loopInv
      q.d)))) (s867 q)).symm.trans (s921 q)

private theorem s923 :
    ((q.d * (q.b * (q.b * q.d))) * (((loopInv q.b) * (q.d * q.d)) * (q.d * q.d))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * (((loopInv q.b) * (q.d * q.d)) *
      slot))) (s867 q)).symm.trans (s922 q)

private theorem s924 :
    ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * ((q.d * q.d) * (q.d * q.d)))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * slot)) (rightAlt q (loopInv q.b) (q.d
      * q.d))).symm.trans (s923 q)

private theorem s925 :
    ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * (q.d * (q.d * (q.d * q.d))))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * slot))) (leftAlt q
      q.d (q.d * q.d))).symm.trans (s924 q)

private theorem s926 :
    ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * (q.d * (1 : L)))) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * (q.d * slot))))
      ((s837 q).symm)).symm.trans (s925 q)

private theorem s927 :
    ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * q.d)) = q.b :=
  (congrArg (fun slot : L => ((q.d * (q.b * (q.b * q.d))) * ((loopInv q.b) * slot)))
      (Loop.mul_one q.d)).symm.trans (s926 q)

private theorem s928 :
    (q.d * (q.b * (q.b * (q.d * ((loopInv q.b) * q.d))))) = q.b :=
  (s78 q q.d q.b ((loopInv q.b) * q.d)).symm.trans (s927 q)

private theorem s929 :
    ((q.d * (q.b * (q.b * q.d))) * (loopInv q.b)) = (q.b * ((q.d * (q.d * q.b)) * (loopInv q.b))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.b))) (s905 q)).symm.trans ((s160 q q.b (q.d *
      (q.d * q.b))).symm)

private theorem s930 :
    ((q.d * q.b) * ((q.b * q.d) * (loopInv q.b))) = (q.b * ((q.d * (q.d * q.b)) * (loopInv q.b))) :=
  (s175 q (q.b * q.d) q.d q.b).symm.trans (s929 q)

private theorem s931 :
    ((q.d * q.b) * (q.b * (q.d * (loopInv q.b)))) = (q.b * ((q.d * (q.d * q.b)) * (loopInv q.b))) :=
  (congrArg (fun slot : L => ((q.d * q.b) * slot)) ((s160 q q.b q.d).symm)).symm.trans (s930 q)

private theorem s932 :
    (q.d * (q.b * (q.b * (q.d * (loopInv q.b))))) = (q.b * ((q.d * (q.d * q.b)) * (loopInv q.b))) :=
  (s414 q q.d q.b).symm.trans (s931 q)

private theorem s933 :
    (q.d * (q.b * (q.b * (q.d * (loopInv q.b))))) = (q.b * (q.d * q.d)) :=
  (s932 q).trans (congrArg (fun slot : L => (q.b * slot)) (s22 q q.d q.b))

private theorem s934 :
    (q.b * ((loopInv (q.b * (q.d * ((loopInv q.b) * q.d)))) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.b * (q.d * ((loopInv q.b) * q.d)))) * (loopInv
      q.b)))) (s928 q)).symm.trans (s8 q q.b (q.b * (q.d * ((loopInv q.b) * q.d))) q.d)

private theorem s935 :
    (q.b * (((loopInv (q.d * ((loopInv q.b) * q.d))) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (slot * (loopInv q.b)))) (loopInv_mul_rev q.b (q.d *
      ((loopInv q.b) * q.d)))).symm.trans (s934 q)

private theorem s936 :
    (q.b * ((((loopInv ((loopInv q.b) * q.d)) * (loopInv q.d)) * (loopInv q.b)) * (loopInv q.b)))
      = q.d :=
  (congrArg (fun slot : L => (q.b * ((slot * (loopInv q.b)) * (loopInv q.b)))) (loopInv_mul_rev
      q.d ((loopInv q.b) * q.d))).symm.trans (s935 q)

private theorem s937 :
    (q.b * (((((loopInv q.d) * (loopInv (loopInv q.b))) * (loopInv q.d)) * (loopInv q.b)) *
      (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (((slot * (loopInv q.d)) * (loopInv q.b)) * (loopInv q.b))))
      (loopInv_mul_rev (loopInv q.b) q.d)).symm.trans (s936 q)

private theorem s938 :
    (q.b * (((((q.d * q.d) * (loopInv (loopInv q.b))) * (loopInv q.d)) * (loopInv q.b)) *
      (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * ((((slot * (loopInv (loopInv q.b))) * (loopInv q.d)) *
      (loopInv q.b)) * (loopInv q.b)))) (s867 q)).symm.trans (s937 q)

private theorem s939 :
    (q.b * (((((q.d * q.d) * q.b) * (loopInv q.d)) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (((((q.d * q.d) * slot) * (loopInv q.d)) * (loopInv q.b)) *
      (loopInv q.b)))) (loopInv_loopInv q.b)).symm.trans (s938 q)

private theorem s940 :
    (q.b * ((((q.d * (q.d * q.b)) * (loopInv q.d)) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (((slot * (loopInv q.d)) * (loopInv q.b)) * (loopInv q.b))))
      (leftAlt q q.d q.b)).symm.trans (s939 q)

private theorem s941 :
    (q.b * ((((q.d * (q.d * q.b)) * (q.d * q.d)) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * ((((q.d * (q.d * q.b)) * slot) * (loopInv q.b)) * (loopInv
      q.b)))) (s867 q)).symm.trans (s940 q)

private theorem s942 :
    (q.b * (((q.d * ((q.d * q.b) * (q.d * q.d))) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * ((slot * (loopInv q.b)) * (loopInv q.b)))) ((s31 q q.d (q.d *
      q.b)).symm)).symm.trans (s941 q)

private theorem s943 :
    (q.b * (((q.d * (q.d * (q.b * (q.d * q.d)))) * (loopInv q.b)) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (((q.d * slot) * (loopInv q.b)) * (loopInv q.b)))) ((s31 q
      q.d q.b).symm)).symm.trans (s942 q)

private theorem s944 :
    (q.b * (((q.d * (q.d * q.b)) * ((q.d * q.d) * (loopInv q.b))) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (slot * (loopInv q.b)))) (s403 q q.d q.b (q.d *
      q.d))).symm.trans (s943 q)

private theorem s945 :
    (q.b * (((q.d * (q.d * q.b)) * (q.d * (q.d * (loopInv q.b)))) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (((q.d * (q.d * q.b)) * slot) * (loopInv q.b)))) (leftAlt q
      q.d (loopInv q.b))).symm.trans (s944 q)

private theorem s946 :
    (q.b * ((q.d * (q.d * (q.b * (q.d * (q.d * (loopInv q.b)))))) * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (slot * (loopInv q.b)))) ((s251 q q.d q.b).symm)).symm.trans
      (s945 q)

private theorem s947 :
    (q.b * ((q.d * (q.d * q.b)) * ((q.d * (q.d * (loopInv q.b))) * (loopInv q.b)))) = q.d :=
  (congrArg (fun slot : L => (q.b * slot)) (s403 q q.d q.b (q.d * (q.d * (loopInv
      q.b))))).symm.trans (s946 q)

private theorem s948 :
    (q.b * ((q.d * (q.d * q.b)) * (q.d * (q.d * ((loopInv q.b) * (loopInv q.b)))))) = q.d :=
  (congrArg (fun slot : L => (q.b * ((q.d * (q.d * q.b)) * slot))) (s33 q q.d (loopInv
      q.b))).symm.trans (s947 q)

private theorem s949 :
    ((q.c * q.b) * (q.a * (q.d * q.d))) = ((q.a * q.c) * ((loopInv q.a) * (q.b * q.a))) :=
  (s918 q).trans ((s297 q q.b q.a).symm).symm

private theorem s950 :
    (q.b * (q.c * q.a)) = ((q.a * q.c) * ((loopInv q.a) * (q.b * q.a))) :=
  (s918 q).symm.trans (s949 q)

private theorem s951 :
    (q.b * (q.c * q.a)) = ((q.c * q.a) * ((loopInv q.a) * (q.b * q.a))) :=
  (s950 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.a) * (q.b * q.a)))) (q.comm
      q.a).symm)

private theorem s952 :
    (q.b * (q.c * q.a)) = ((q.d * (q.c * q.b)) * (q.a * q.d)) :=
  (s951 q).trans (s804 q)

private theorem s953 :
    ((loopInv (q.d * q.d)) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv (q.d *
      q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => ((loopInv (q.d * q.d)) * (slot * (loopInv (q.d * q.d))))) (s918
      q)).symm.trans ((s93 q q.a (q.d * q.d) (q.c * q.b)).symm)

private theorem s954 :
    (((loopInv q.d) * (loopInv q.d)) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) =
      (((loopInv (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (slot * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))))
      (loopInv_mul_rev q.d q.d)).symm.trans (s953 q)

private theorem s955 :
    (((q.d * q.d) * (loopInv q.d)) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv
      (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => ((slot * (loopInv q.d)) * ((q.b * (q.c * q.a)) * (loopInv (q.d *
      q.d))))) (s867 q)).symm.trans (s954 q)

private theorem s956 :
    (((q.d * q.d) * (q.d * q.d)) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv
      (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (((q.d * q.d) * slot) * ((q.b * (q.c * q.a)) * (loopInv (q.d *
      q.d))))) (s867 q)).symm.trans (s955 q)

private theorem s957 :
    ((q.d * (q.d * (q.d * q.d))) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv
      (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (slot * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d))))) (leftAlt q
      q.d (q.d * q.d))).symm.trans (s956 q)

private theorem s958 :
    ((q.d * (1 : L)) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv (q.d * q.d)) *
      (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => ((q.d * slot) * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))))
      ((s837 q).symm)).symm.trans (s957 q)

private theorem s959 :
    (q.d * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))) = (((loopInv (q.d * q.d)) * (q.c *
      q.b)) * q.a) :=
  (congrArg (fun slot : L => (slot * ((q.b * (q.c * q.a)) * (loopInv (q.d * q.d)))))
      (Loop.mul_one q.d)).symm.trans (s958 q)

private theorem s960 :
    (q.d * ((q.b * (q.c * q.a)) * ((loopInv q.d) * (loopInv q.d)))) = (((loopInv (q.d * q.d)) *
      (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * slot))) (loopInv_mul_rev q.d
      q.d)).symm.trans (s959 q)

private theorem s961 :
    (q.d * ((q.b * (q.c * q.a)) * ((q.d * q.d) * (loopInv q.d)))) = (((loopInv (q.d * q.d)) *
      (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * (slot * (loopInv q.d))))) (s867
      q)).symm.trans (s960 q)

private theorem s962 :
    (q.d * ((q.b * (q.c * q.a)) * ((q.d * q.d) * (q.d * q.d)))) = (((loopInv (q.d * q.d)) * (q.c
      * q.b)) * q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * ((q.d * q.d) * slot)))) (s867
      q)).symm.trans (s961 q)

private theorem s963 :
    (q.d * ((q.b * (q.c * q.a)) * (q.d * (q.d * (q.d * q.d))))) = (((loopInv (q.d * q.d)) * (q.c
      * q.b)) * q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * slot))) (leftAlt q q.d (q.d *
      q.d))).symm.trans (s962 q)

private theorem s964 :
    (q.d * ((q.b * (q.c * q.a)) * (q.d * (1 : L)))) = (((loopInv (q.d * q.d)) * (q.c * q.b)) *
      q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * (q.d * slot)))) ((s837
      q).symm)).symm.trans (s963 q)

private theorem s965 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = (((loopInv (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (congrArg (fun slot : L => (q.d * ((q.b * (q.c * q.a)) * slot))) (Loop.mul_one q.d)).symm.trans
      (s964 q)

private theorem s966 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = ((((loopInv q.d) * (loopInv q.d)) * (q.c * q.b)) * q.a) :=
  (s965 q).trans (congrArg (fun slot : L => ((slot * (q.c * q.b)) * q.a)) (loopInv_mul_rev q.d q.d))

private theorem s967 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = ((((q.d * q.d) * (loopInv q.d)) * (q.c * q.b)) * q.a) :=
  (s966 q).trans (congrArg (fun slot : L => (((slot * (loopInv q.d)) * (q.c * q.b)) * q.a)) (s867
      q))

private theorem s968 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = ((((q.d * q.d) * (q.d * q.d)) * (q.c * q.b)) * q.a) :=
  (s967 q).trans (congrArg (fun slot : L => ((((q.d * q.d) * slot) * (q.c * q.b)) * q.a)) (s867 q))

private theorem s969 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = (((q.d * (q.d * (q.d * q.d))) * (q.c * q.b)) * q.a) :=
  (s968 q).trans (congrArg (fun slot : L => ((slot * (q.c * q.b)) * q.a)) (leftAlt q q.d (q.d *
      q.d)))

private theorem s970 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = (((q.d * (1 : L)) * (q.c * q.b)) * q.a) :=
  (s969 q).trans (congrArg (fun slot : L => (((q.d * slot) * (q.c * q.b)) * q.a)) ((s837 q).symm))

private theorem s971 :
    (q.d * ((q.b * (q.c * q.a)) * q.d)) = ((q.d * (q.c * q.b)) * q.a) :=
  (s970 q).trans (congrArg (fun slot : L => ((slot * (q.c * q.b)) * q.a)) (Loop.mul_one q.d))

private theorem s972 :
    ((q.b * (q.c * q.a)) * (loopInv (q.a * q.d))) = (q.d * (q.c * q.b)) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.a * q.d)))) ((s952 q).symm)).symm.trans
      (mul_loopInv_cancel_right (q.d * (q.c * q.b)) (q.a * q.d))

private theorem s973 :
    ((q.b * (q.c * q.a)) * ((loopInv q.d) * (loopInv q.a))) = (q.d * (q.c * q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.c * q.a)) * slot)) (loopInv_mul_rev q.a q.d)).symm.trans
      (s972 q)

private theorem s974 :
    ((q.b * (q.c * q.a)) * ((q.d * q.d) * (loopInv q.a))) = (q.d * (q.c * q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.c * q.a)) * (slot * (loopInv q.a)))) (s867 q)).symm.trans
      (s973 q)

private theorem s975 :
    ((q.b * (q.c * q.a)) * (q.d * (q.d * (loopInv q.a)))) = (q.d * (q.c * q.b)) :=
  (congrArg (fun slot : L => ((q.b * (q.c * q.a)) * slot)) (leftAlt q q.d (loopInv
      q.a))).symm.trans (s974 q)

private theorem s976 :
    ((q.b * (q.c * q.a)) * (loopInv q.a)) = (((q.d * (q.c * q.b)) * q.a) * (q.d * (loopInv q.a))) :=
  (congrArg (fun slot : L => (slot * (loopInv q.a))) ((s952 q).symm)).symm.trans (s175 q q.d (q.d
      * (q.c * q.b)) q.a)

private theorem s977 :
    ((q.b * q.a) * (q.c * (loopInv q.a))) = (((q.d * (q.c * q.b)) * q.a) * (q.d * (loopInv q.a))) :=
  ((s350 q q.b q.a).symm).symm.trans (s976 q)

private theorem s978 :
    (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d)))))) = (((q.d * (q.c * q.b)) * q.a) * (q.d *
      (loopInv q.a))) :=
  (s873 q).symm.trans (s977 q)

private theorem s979 :
    (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d)))))) = ((q.d * ((q.b * (q.c * q.a)) * q.d)) *
      (q.d * (loopInv q.a))) :=
  (s978 q).trans (congrArg (fun slot : L => (slot * (q.d * (loopInv q.a)))) ((s971 q).symm))

private theorem s980 :
    (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d)))))) = (q.d * ((q.b * (q.c * q.a)) * (q.d *
      (q.d * (loopInv q.a))))) :=
  (s979 q).trans (s3 q q.d (q.b * (q.c * q.a)) (q.d * (loopInv q.a)))

private theorem s981 :
    (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d)))))) = (q.d * (q.d * (q.c * q.b))) :=
  (s980 q).trans (congrArg (fun slot : L => (q.d * slot)) (s975 q))

private theorem s982 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * (q.c * (((loopInv q.c) * (loopInv
      q.b)) * (q.a * q.d)))) :=
  (congrArg (fun slot : L => (slot * (q.a * q.d))) (s717 q)).symm.trans (s318 q (q.a * q.d)
      ((loopInv q.c) * (loopInv q.b)))

private theorem s983 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * ((q.c * q.b) * ((loopInv q.b) * ((loopInv q.c) * (q.a * q.d)))))))) :=
  (s982 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (q.c * slot))) ((s336 q q.b q.c (q.a *
      q.d)).symm))

private theorem s984 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * ((q.c * q.b) * ((loopInv q.b) * ((q.a * q.d) * (loopInv q.c)))))))) :=
  (s983 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * ((q.c * q.b) * ((loopInv q.b) * slot))))))) (s105 q (q.a * q.d)))

private theorem s985 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * ((q.c * q.b) * ((loopInv q.b) * (q.a * (q.d * (loopInv q.c))))))))) :=
  (s984 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * ((q.c * q.b) * ((loopInv q.b) * slot))))))) (s724 q))

private theorem s986 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * q.a)))) :=
  (s985 q).trans (congrArg (fun slot : L => ((q.a * q.d) * (q.c * ((loopInv q.c) * ((loopInv q.b)
      * slot))))) ((s511 q).symm))

private theorem s987 :
    ((q.a * (loopInv q.b)) * (q.a * q.d)) = ((q.a * q.d) * ((loopInv q.b) * q.a)) :=
  (s986 q).trans (congrArg (fun slot : L => ((q.a * q.d) * slot)) (mul_loopInv_cancel_left q.c
      ((loopInv q.b) * q.a)))

private theorem s988 :
    ((q.d * (q.a * q.b)) * (q.d * (((loopInv q.b) * q.d) * q.d))) = (q.d * ((q.a * (q.d * q.d)) *
      q.d)) :=
  ((s19 q q.d (q.a * q.b) ((loopInv q.b) * q.d)).symm).trans (congrArg (fun slot : L => (q.d *
      (slot * q.d))) ((s815 q).symm))

private theorem s989 :
    ((q.d * (q.a * q.b)) * (q.d * ((loopInv q.b) * (q.d * q.d)))) = (q.d * ((q.a * (q.d * q.d)) *
      q.d)) :=
  (congrArg (fun slot : L => ((q.d * (q.a * q.b)) * (q.d * slot))) (rightAlt q (loopInv q.b)
      q.d)).symm.trans (s988 q)

private theorem s990 :
    ((q.d * (q.a * q.b)) * (q.d * ((loopInv q.b) * (q.d * q.d)))) = (q.d * (q.a * (q.d * (q.d *
      q.d)))) :=
  (s989 q).trans (congrArg (fun slot : L => (q.d * slot)) (s26 q q.a q.d))

private theorem s991 :
    ((q.d * (q.a * q.b)) * (q.d * ((loopInv q.b) * (q.d * q.d)))) = (q.d * (q.a * (1 : L))) :=
  (s990 q).trans (congrArg (fun slot : L => (q.d * (q.a * slot))) ((s837 q).symm))

private theorem s992 :
    ((q.d * (q.a * q.b)) * (q.d * ((loopInv q.b) * (q.d * q.d)))) = (q.d * q.a) :=
  (s991 q).trans (congrArg (fun slot : L => (q.d * slot)) (Loop.mul_one q.a))

private theorem s993 :
    ((loopInv q.d) * (q.d * (q.b * q.d))) = ((q.c * q.b) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => ((loopInv q.d) * slot)) (s821 q)).symm.trans
      (loopInv_mul_cancel_left q.d ((q.c * q.b) * (q.d * (loopInv q.c))))

private theorem s994 :
    ((q.d * q.d) * (q.d * (q.b * q.d))) = ((q.c * q.b) * (q.d * (loopInv q.c))) :=
  (congrArg (fun slot : L => (slot * (q.d * (q.b * q.d)))) (s867 q)).symm.trans (s993 q)

private theorem s995 :
    (q.d * (q.d * (q.d * (q.b * q.d)))) = ((q.c * q.b) * (q.d * (loopInv q.c))) :=
  (leftAlt q q.d (q.d * (q.b * q.d))).symm.trans (s994 q)

private theorem s996 :
    (q.b * q.d) = ((q.c * q.b) * (q.d * (loopInv q.c))) :=
  ((s844 q (q.b * q.d)).symm).symm.trans (s995 q)

private theorem s997 :
    (q.d * ((q.c * q.d) * ((q.c * q.b) * (q.d * (loopInv q.c))))) = (q.c * (q.d * (q.d * (q.b *
      q.d)))) :=
  ((s320 q q.d ((q.c * q.b) * (q.d * (loopInv q.c)))).symm).trans (congrArg (fun slot : L => (q.c
      * (q.d * slot))) (s821 q))

private theorem s998 :
    (q.d * ((q.c * q.d) * (q.b * q.d))) = (q.c * (q.d * (q.d * (q.b * q.d)))) :=
  (congrArg (fun slot : L => (q.d * ((q.c * q.d) * slot))) ((s996 q).symm)).symm.trans (s997 q)

private theorem s999 :
    (q.d * (q.d * (q.d * (q.c * (q.d * (q.d * (q.b * q.d))))))) = (q.c * (q.d * (q.d * (q.b *
      q.d)))) :=
  (congrArg (fun slot : L => (q.d * slot)) ((s870 q (q.b * q.d)).symm)).symm.trans (s998 q)

private theorem s1000 :
    (q.d * (q.d * (q.d * (q.c * q.b)))) = (q.c * (q.d * (q.d * (q.b * q.d)))) :=
  (congrArg (fun slot : L => (q.d * slot)) (s981 q)).symm.trans (s999 q)

private theorem s1001 :
    (q.c * q.b) = (q.c * (q.d * (q.d * (q.b * q.d)))) :=
  ((s844 q (q.c * q.b)).symm).symm.trans (s1000 q)

private theorem s1002 :
    ((q.d * (q.b * q.d)) * (loopInv (q.d * (loopInv q.c)))) = ((q.d * (q.d * (loopInv q.c))) *
      ((loopInv (q.d * (loopInv q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => (slot * (loopInv (q.d * (loopInv q.c))))) (s821 q)).symm.trans (s188
      q (q.c * q.b) q.d (q.d * (loopInv q.c)))

private theorem s1003 :
    ((q.d * (q.b * q.d)) * ((loopInv (loopInv q.c)) * (loopInv q.d))) = ((q.d * (q.d * (loopInv
      q.c))) * ((loopInv (q.d * (loopInv q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => ((q.d * (q.b * q.d)) * slot)) (loopInv_mul_rev q.d (loopInv
      q.c))).symm.trans (s1002 q)

private theorem s1004 :
    ((q.d * (q.b * q.d)) * (q.c * (loopInv q.d))) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv
      (q.d * (loopInv q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => ((q.d * (q.b * q.d)) * (slot * (loopInv q.d)))) (loopInv_loopInv
      q.c)).symm.trans (s1003 q)

private theorem s1005 :
    ((q.d * (q.b * q.d)) * (q.c * (q.d * q.d))) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv (q.d
      * (loopInv q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => ((q.d * (q.b * q.d)) * (q.c * slot))) (s867 q)).symm.trans (s1004 q)

private theorem s1006 :
    (q.d * (q.c * ((q.b * q.d) * (q.d * q.d)))) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv (q.d
      * (loopInv q.c))) * (q.c * q.b))) :=
  (s283 q q.d (q.b * q.d)).symm.trans (s1005 q)

private theorem s1007 :
    (q.d * (q.c * (q.b * (q.d * (q.d * q.d))))) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv (q.d
      * (loopInv q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => (q.d * (q.c * slot))) (s27 q q.b q.d)).symm.trans (s1006 q)

private theorem s1008 :
    (q.d * (q.c * (q.b * (1 : L)))) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv (q.d * (loopInv
      q.c))) * (q.c * q.b))) :=
  (congrArg (fun slot : L => (q.d * (q.c * (q.b * slot)))) ((s837 q).symm)).symm.trans (s1007 q)

private theorem s1009 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * ((loopInv (q.d * (loopInv q.c))) *
      (q.c * q.b))) :=
  (congrArg (fun slot : L => (q.d * (q.c * slot))) (Loop.mul_one q.b)).symm.trans (s1008 q)

private theorem s1010 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * (((loopInv (loopInv q.c)) * (loopInv
      q.d)) * (q.c * q.b))) :=
  (s1009 q).trans (congrArg (fun slot : L => ((q.d * (q.d * (loopInv q.c))) * (slot * (q.c *
      q.b)))) (loopInv_mul_rev q.d (loopInv q.c)))

private theorem s1011 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * ((q.c * (loopInv q.d)) * (q.c * q.b))) :=
  (s1010 q).trans (congrArg (fun slot : L => ((q.d * (q.d * (loopInv q.c))) * ((slot * (loopInv
      q.d)) * (q.c * q.b)))) (loopInv_loopInv q.c))

private theorem s1012 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * ((q.c * (q.d * q.d)) * (q.c * q.b))) :=
  (s1011 q).trans (congrArg (fun slot : L => ((q.d * (q.d * (loopInv q.c))) * ((q.c * slot) *
      (q.c * q.b)))) (s867 q))

private theorem s1013 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * (q.c * (q.c * ((q.d * q.d) * q.b)))) :=
  (s1012 q).trans (congrArg (fun slot : L => ((q.d * (q.d * (loopInv q.c))) * slot)) ((s1 q (q.d
      * q.d) q.b).symm))

private theorem s1014 :
    (q.d * (q.c * q.b)) = ((q.d * (q.d * (loopInv q.c))) * (q.c * (q.c * (q.d * (q.d * q.b))))) :=
  (s1013 q).trans (congrArg (fun slot : L => ((q.d * (q.d * (loopInv q.c))) * (q.c * (q.c *
      slot)))) (leftAlt q q.d q.b))

private theorem s1015 :
    (q.d * (q.c * q.b)) = ((q.d * (loopInv q.c)) * (q.c * ((q.d * (loopInv q.c)) * (q.c * (q.c *
      (q.d * (q.d * q.b))))))) :=
  (s1014 q).trans (s207 q q.d q.c (q.c * (q.c * (q.d * (q.d * q.b)))))

private theorem s1016 :
    (q.d * (q.c * q.b)) = ((q.d * (loopInv q.c)) * (q.c * (q.c * (q.d * ((loopInv q.c) *
      ((loopInv q.c) * (q.c * (q.c * (q.d * (q.d * q.b)))))))))) :=
  (s1015 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.c)) * (q.c * slot))) ((s181 q q.d
      (q.c * (q.c * (q.d * (q.d * q.b))))).symm))

private theorem s1017 :
    (q.d * (q.c * q.b)) = ((q.d * (loopInv q.c)) * (q.c * (q.c * (q.d * ((loopInv q.c) * (q.c *
      (q.d * (q.d * q.b)))))))) :=
  (s1016 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.c)) * (q.c * (q.c * (q.d *
      ((loopInv q.c) * slot)))))) (loopInv_mul_cancel_left q.c (q.c * (q.d * (q.d * q.b)))))

private theorem s1018 :
    (q.d * (q.c * q.b)) = ((q.d * (loopInv q.c)) * (q.c * (q.c * (q.d * (q.d * (q.d * q.b)))))) :=
  (s1017 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.c)) * (q.c * (q.c * (q.d *
      slot))))) (loopInv_mul_cancel_left q.c (q.d * (q.d * q.b))))

private theorem s1019 :
    (q.d * (q.c * q.b)) = ((q.d * (loopInv q.c)) * (q.c * (q.c * q.b))) :=
  (s1018 q).trans (congrArg (fun slot : L => ((q.d * (loopInv q.c)) * (q.c * (q.c * slot))))
      ((s844 q q.b).symm))

private theorem s1020 :
    (q.d * (q.c * q.b)) = (q.c * (q.d * ((loopInv q.c) * ((loopInv q.c) * (q.c * (q.c * q.b)))))) :=
  (s1019 q).trans ((s181 q q.d (q.c * (q.c * q.b))).symm)

private theorem s1021 :
    (q.d * (q.c * q.b)) = (q.c * (q.d * ((loopInv q.c) * (q.c * q.b)))) :=
  (s1020 q).trans (congrArg (fun slot : L => (q.c * (q.d * ((loopInv q.c) * slot))))
      (loopInv_mul_cancel_left q.c (q.c * q.b)))

private theorem s1022 :
    (q.d * (q.c * q.b)) = (q.c * (q.d * q.b)) :=
  (s1021 q).trans (congrArg (fun slot : L => (q.c * (q.d * slot))) (loopInv_mul_cancel_left q.c
      q.b))

private theorem s1023 :
    ((((loopInv (q.d * (loopInv q.c))) * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv
      (q.d * (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  ((s196 q (q.d * (loopInv q.c)) q.d (q.c * q.b)).symm).trans (congrArg (fun slot : L =>
      ((loopInv (q.d * (loopInv q.c))) * slot)) (s821 q))

private theorem s1024 :
    (((((loopInv (loopInv q.c)) * (loopInv q.d)) * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))) =
      ((loopInv (q.d * (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (((slot * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))))
      (loopInv_mul_rev q.d (loopInv q.c))).symm.trans (s1023 q)

private theorem s1025 :
    ((((q.c * (loopInv q.d)) * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv (q.d *
      (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => ((((slot * (loopInv q.d)) * q.d) * (q.c * q.b)) * (q.d * (loopInv
      q.c)))) (loopInv_loopInv q.c)).symm.trans (s1024 q)

private theorem s1026 :
    ((((q.c * (q.d * q.d)) * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv (q.d *
      (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => ((((q.c * slot) * q.d) * (q.c * q.b)) * (q.d * (loopInv q.c))))
      (s867 q)).symm.trans (s1025 q)

private theorem s1027 :
    (((q.c * (q.d * (q.d * q.d))) * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv (q.d *
      (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => ((slot * (q.c * q.b)) * (q.d * (loopInv q.c)))) (s26 q q.c
      q.d)).symm.trans (s1026 q)

private theorem s1028 :
    (((q.c * (1 : L)) * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv (q.d * (loopInv q.c)))
      * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (((q.c * slot) * (q.c * q.b)) * (q.d * (loopInv q.c)))) ((s837
      q).symm)).symm.trans (s1027 q)

private theorem s1029 :
    ((q.c * (q.c * q.b)) * (q.d * (loopInv q.c))) = ((loopInv (q.d * (loopInv q.c))) * (q.d *
      (q.b * q.d))) :=
  (congrArg (fun slot : L => ((slot * (q.c * q.b)) * (q.d * (loopInv q.c)))) (Loop.mul_one
      q.c)).symm.trans (s1028 q)

private theorem s1030 :
    (q.c * (q.b * (q.c * (q.d * (loopInv q.c))))) = ((loopInv (q.d * (loopInv q.c))) * (q.d *
      (q.b * q.d))) :=
  (s80 q q.b (q.d * (loopInv q.c))).symm.trans (s1029 q)

private theorem s1031 :
    (q.c * (q.b * q.d)) = ((loopInv (q.d * (loopInv q.c))) * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (q.c * (q.b * slot))) (s39 q q.d)).symm.trans (s1030 q)

private theorem s1032 :
    (q.c * (q.b * q.d)) = (((loopInv (loopInv q.c)) * (loopInv q.d)) * (q.d * (q.b * q.d))) :=
  (s1031 q).trans (congrArg (fun slot : L => (slot * (q.d * (q.b * q.d)))) (loopInv_mul_rev q.d
      (loopInv q.c)))

private theorem s1033 :
    (q.c * (q.b * q.d)) = ((q.c * (loopInv q.d)) * (q.d * (q.b * q.d))) :=
  (s1032 q).trans (congrArg (fun slot : L => ((slot * (loopInv q.d)) * (q.d * (q.b * q.d))))
      (loopInv_loopInv q.c))

private theorem s1034 :
    (q.c * (q.b * q.d)) = ((q.c * (q.d * q.d)) * (q.d * (q.b * q.d))) :=
  (s1033 q).trans (congrArg (fun slot : L => ((q.c * slot) * (q.d * (q.b * q.d)))) (s867 q))

private theorem s1035 :
    (q.c * (q.b * q.d)) = (q.d * (q.c * (q.d * (q.d * (q.b * q.d))))) :=
  (s1034 q).trans (s141 q q.d (q.d * (q.b * q.d)))

private theorem s1036 :
    (q.c * (q.b * q.d)) = (q.d * (q.c * q.b)) :=
  (s1035 q).trans (congrArg (fun slot : L => (q.d * slot)) ((s1001 q).symm))

private theorem s1037 :
    (q.c * (q.b * q.d)) = (q.c * (q.d * q.b)) :=
  (s1036 q).trans (s1022 q)

private theorem s1038 :
    ((loopInv q.c) * (q.c * (q.b * q.d))) = (q.d * q.b) :=
  (congrArg (fun slot : L => ((loopInv q.c) * slot)) ((s1037 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.c (q.d * q.b))

private theorem s1039 :
    (q.b * q.d) = (q.d * q.b) :=
  (loopInv_mul_cancel_left q.c (q.b * q.d)).symm.trans (s1038 q)

private theorem s1040 :
    (q.b * ((q.d * (q.b * q.d)) * (q.d * (q.d * ((loopInv q.b) * (loopInv q.b)))))) = q.d :=
  (congrArg (fun slot : L => (q.b * ((q.d * slot) * (q.d * (q.d * ((loopInv q.b) * (loopInv
      q.b))))))) ((s1039 q).symm)).symm.trans (s948 q)

private theorem s1041 :
    (q.b * (q.d * (q.b * (q.d * (q.d * (q.d * ((loopInv q.b) * (loopInv q.b)))))))) = q.d :=
  (congrArg (fun slot : L => (q.b * slot)) (s3 q q.d q.b (q.d * (q.d * ((loopInv q.b) * (loopInv
      q.b)))))).symm.trans (s1040 q)

private theorem s1042 :
    (q.b * (q.d * (q.b * ((loopInv q.b) * (loopInv q.b))))) = q.d :=
  (congrArg (fun slot : L => (q.b * (q.d * (q.b * slot)))) ((s844 q ((loopInv q.b) * (loopInv
      q.b))).symm)).symm.trans (s1041 q)

private theorem s1043 :
    (q.b * (q.d * (loopInv q.b))) = q.d :=
  (congrArg (fun slot : L => (q.b * (q.d * slot))) (mul_loopInv_cancel_left q.b (loopInv
      q.b))).symm.trans (s1042 q)

private theorem s1044 :
    (q.d * (q.b * q.d)) = (q.b * (q.d * q.d)) :=
  (congrArg (fun slot : L => (q.d * (q.b * slot))) (s1043 q)).symm.trans (s933 q)

private theorem s1045 :
    ((loopInv q.d) * (q.b * q.d)) = q.b :=
  (congrArg (fun slot : L => ((loopInv q.d) * slot)) ((s1039 q).symm)).symm.trans
      (loopInv_mul_cancel_left q.d q.b)

private theorem s1046 :
    ((q.d * q.d) * (q.b * q.d)) = q.b :=
  (congrArg (fun slot : L => (slot * (q.b * q.d))) (s867 q)).symm.trans (s1045 q)

private theorem s1047 :
    (q.d * (q.d * (q.b * q.d))) = q.b :=
  (leftAlt q q.d (q.b * q.d)).symm.trans (s1046 q)

private theorem s1048 :
    (q.d * (q.b * (q.d * q.d))) = q.b :=
  (congrArg (fun slot : L => (q.d * slot)) (s1044 q)).symm.trans (s1047 q)

private theorem s1049 :
    (loopInv (q.b * q.d)) = ((loopInv q.b) * (loopInv q.d)) :=
  (congrArg (fun slot : L => (loopInv slot)) ((s1039 q).symm)).symm.trans (loopInv_mul_rev q.d q.b)

private theorem s1050 :
    ((loopInv q.d) * (loopInv q.b)) = ((loopInv q.b) * (loopInv q.d)) :=
  (loopInv_mul_rev q.b q.d).symm.trans (s1049 q)

private theorem s1051 :
    ((q.d * q.d) * (loopInv q.b)) = ((loopInv q.b) * (loopInv q.d)) :=
  (congrArg (fun slot : L => (slot * (loopInv q.b))) (s867 q)).symm.trans (s1050 q)

private theorem s1052 :
    (q.d * (q.d * (loopInv q.b))) = ((loopInv q.b) * (loopInv q.d)) :=
  (leftAlt q q.d (loopInv q.b)).symm.trans (s1051 q)

private theorem s1053 :
    (q.d * (q.d * (loopInv q.b))) = ((loopInv q.b) * (q.d * q.d)) :=
  (s1052 q).trans (congrArg (fun slot : L => ((loopInv q.b) * slot)) (s867 q))

private theorem s1054 :
    ((q.b * (loopInv q.a)) * (q.a * q.d)) = (q.d * q.b) :=
  (s916 q).trans (congrArg (fun slot : L => (q.d * slot)) (s1048 q))

private theorem s1055 :
    ((q.b * (loopInv q.a)) * (q.a * q.d)) = (q.b * q.d) :=
  (s1054 q).trans ((s1039 q).symm)

private theorem s1056 :
    ((q.d * (q.a * q.b)) * (q.d * (q.d * (q.d * (loopInv q.b))))) = (q.d * q.a) :=
  (congrArg (fun slot : L => ((q.d * (q.a * q.b)) * (q.d * slot))) ((s1053 q).symm)).symm.trans
      (s992 q)

private theorem s1057 :
    ((q.d * (q.a * q.b)) * (loopInv q.b)) = (q.d * q.a) :=
  (congrArg (fun slot : L => ((q.d * (q.a * q.b)) * slot)) ((s844 q (loopInv
      q.b)).symm)).symm.trans (s1056 q)

private theorem s1058 (v103 : L) :
    ((q.d * q.b) * v103) = (q.d * (q.d * (q.b * (q.d * (q.d * v103))))) :=
  (congrArg (fun slot : L => ((q.d * slot) * v103)) (s1048 q)).symm.trans (s85 q q.d q.d q.b v103)

private theorem s1059 (v0 : L) :
    ((q.b * q.d) * v0) = (q.d * (q.d * (q.b * (q.d * (q.d * v0))))) :=
  (congrArg (fun slot : L => (slot * v0)) ((s1039 q).symm)).symm.trans (s1058 q v0)

private theorem s1060 :
    ((q.b * q.d) * ((loopInv (q.a * q.d)) * ((loopInv (q.b * (loopInv q.a))) * (q.a * q.d)))) =
      (q.a * q.d) :=
  (congrArg (fun slot : L => (slot * ((loopInv (q.a * q.d)) * ((loopInv (q.b * (loopInv q.a))) *
      (q.a * q.d))))) (s1055 q)).symm.trans (s158 q (q.b * (loopInv q.a)) (q.a * q.d))

private theorem s1061 :
    ((q.b * q.d) * (((loopInv q.d) * (loopInv q.a)) * ((loopInv (q.b * (loopInv q.a))) * (q.a *
      q.d)))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * (slot * ((loopInv (q.b * (loopInv q.a))) * (q.a *
      q.d))))) (loopInv_mul_rev q.a q.d)).symm.trans (s1060 q)

private theorem s1062 :
    ((q.b * q.d) * (((q.d * q.d) * (loopInv q.a)) * ((loopInv (q.b * (loopInv q.a))) * (q.a *
      q.d)))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((slot * (loopInv q.a)) * ((loopInv (q.b * (loopInv
      q.a))) * (q.a * q.d))))) (s867 q)).symm.trans (s1061 q)

private theorem s1063 :
    ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * ((loopInv (q.b * (loopInv q.a))) * (q.a *
      q.d)))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * (slot * ((loopInv (q.b * (loopInv q.a))) * (q.a *
      q.d))))) (leftAlt q q.d (loopInv q.a))).symm.trans (s1062 q)

private theorem s1064 :
    ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * (((loopInv (loopInv q.a)) * (loopInv q.b)) *
      (q.a * q.d)))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * (slot * (q.a *
      q.d))))) (loopInv_mul_rev q.b (loopInv q.a))).symm.trans (s1063 q)

private theorem s1065 :
    ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * ((q.a * (loopInv q.b)) * (q.a * q.d)))) =
      (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * ((slot * (loopInv
      q.b)) * (q.a * q.d))))) (loopInv_loopInv q.a)).symm.trans (s1064 q)

private theorem s1066 :
    ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * ((q.a * q.d) * ((loopInv q.b) * q.a)))) =
      (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((q.d * (q.d * (loopInv q.a))) * slot))) (s987
      q)).symm.trans (s1065 q)

private theorem s1067 :
    ((q.b * q.d) * ((q.d * (loopInv q.a)) * (q.a * ((q.d * (loopInv q.a)) * ((q.a * q.d) *
      ((loopInv q.b) * q.a)))))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * slot)) (s207 q q.d q.a ((q.a * q.d) * ((loopInv q.b)
      * q.a)))).symm.trans (s1066 q)

private theorem s1068 :
    ((q.b * q.d) * ((q.d * (loopInv q.a)) * (q.a * ((loopInv q.a) * ((q.a * (q.d * q.d)) *
      ((loopInv q.b) * q.a)))))) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((q.d * (loopInv q.a)) * (q.a * slot)))) (s885 q q.a
      ((loopInv q.b) * q.a))).symm.trans (s1067 q)

private theorem s1069 :
    ((q.b * q.d) * ((q.d * (loopInv q.a)) * ((q.a * (q.d * q.d)) * ((loopInv q.b) * q.a)))) =
      (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * ((q.d * (loopInv q.a)) * slot)))
      (mul_loopInv_cancel_left q.a ((q.a * (q.d * q.d)) * ((loopInv q.b) * q.a)))).symm.trans
      (s1068 q)

private theorem s1070 :
    ((q.b * q.d) * ((loopInv q.b) * q.a)) = (q.a * q.d) :=
  (congrArg (fun slot : L => ((q.b * q.d) * slot)) (s866 q q.a ((loopInv q.b) * q.a))).symm.trans
      (s1069 q)

private theorem s1071 :
    (q.d * (q.d * (q.b * (q.d * (q.d * ((loopInv q.b) * q.a)))))) = (q.a * q.d) :=
  (s1059 q ((loopInv q.b) * q.a)).symm.trans (s1070 q)

private theorem s1072 :
    (q.d * q.a) = ((q.d * q.b) * ((loopInv q.b) * ((q.a * q.b) * (loopInv q.b)))) :=
  (s1057 q).symm.trans (s12 q q.d q.b (q.a * q.b))

private theorem s1073 :
    (q.d * q.a) = ((q.b * q.d) * ((loopInv q.b) * ((q.a * q.b) * (loopInv q.b)))) :=
  (s1072 q).trans (congrArg (fun slot : L => (slot * ((loopInv q.b) * ((q.a * q.b) * (loopInv
      q.b))))) ((s1039 q).symm))

private theorem s1074 :
    (q.d * q.a) = ((q.b * q.d) * ((loopInv q.b) * q.a)) :=
  (s1073 q).trans (congrArg (fun slot : L => ((q.b * q.d) * ((loopInv q.b) * slot)))
      (mul_loopInv_cancel_right q.a q.b))

private theorem s1075 :
    (q.d * q.a) = (q.d * (q.d * (q.b * (q.d * (q.d * ((loopInv q.b) * q.a)))))) :=
  (s1074 q).trans (s1059 q ((loopInv q.b) * q.a))

private theorem s1076 :
    (q.d * q.a) = (q.a * q.d) :=
  (s1075 q).trans (s1071 q)

private theorem s1077 : (q.d * (q.d * q.d)) = (1 : L) := (s837 q).symm

private theorem s1078 : (q.d * q.b) = (q.b * q.d) := (s1039 q).symm

private theorem s1079 (v1 v101 v102 : L) :
    (((((v102 * v101) * v1) * v101) * v102) * v101) = ((v102 * v101) * ((v1 * v101) * (v102 *
      v101))) :=
  (MoufangLoop.moufang_right v101 v102 ((v102 * v101) * v1)).trans ((s4 q (v102 * v101) v1
      v101).symm)

private theorem s1080 (v0 v1 v2 : L) :
    (((v0 * (v1 * (v2 * v1))) * v0) * v1) = ((v0 * v1) * ((v2 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => ((slot * v0) * v1)) (MoufangLoop.moufang_right v1 v2 v0)).symm.trans
      (s1079 q v2 v1 v0)

private theorem s1081 (v0 v1 v2 : L) :
    ((v0 * ((v1 * (v2 * v1)) * v0)) * v1) = ((v0 * v1) * ((v2 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => (slot * v1)) (MoufangLoop.flexible v0 (v1 * (v2 * v1)))).symm.trans
      (s1080 q v0 v1 v2)

private theorem s1082 (v0 v1 v2 : L) :
    ((v0 * (v1 * (v2 * (v1 * v0)))) * v1) = ((v0 * v1) * ((v2 * v1) * (v0 * v1))) :=
  (congrArg (fun slot : L => ((v0 * slot) * v1)) (s3 q v1 v2 v0)).symm.trans (s1081 q v0 v1 v2)

private theorem s1083 (v0 v1 v2 : L) :
    (v0 * (v1 * (v2 * (v1 * (v0 * v1))))) = ((v0 * v1) * ((v2 * v1) * (v0 * v1))) :=
  (s85 q v0 v1 v2 v1).symm.trans (s1082 q v0 v1 v2)

private theorem s1084 (v100 v101 : L) :
    ((v100 * (v101 * (q.d * q.d))) * q.d) = ((v100 * (loopInv q.d)) * (q.d * v101)) :=
  (congrArg (fun slot : L => ((v100 * (v101 * slot)) * q.d)) (s867 q)).symm.trans ((s193 q v101
      v100 q.d).symm)

private theorem s1085 (v0 v1 : L) :
    ((v0 * (v1 * (q.d * q.d))) * q.d) = ((v0 * (q.d * q.d)) * (q.d * v1)) :=
  (s1084 q v0 v1).trans (congrArg (fun slot : L => ((v0 * slot) * (q.d * v1))) (s867 q))

private theorem s1086 :
    ((q.b * q.d) * (((q.a * q.d) * q.d) * (q.b * q.d))) = (q.b * (q.d * (q.a * q.b))) :=
  ((s1083 q q.b q.d (q.a * q.d)).symm).trans (congrArg (fun slot : L => (q.b * (q.d * slot)))
      (s898 q))

private theorem s1087 :
    ((q.b * q.d) * ((q.a * (q.d * q.d)) * (q.b * q.d))) = (q.b * (q.d * (q.a * q.b))) :=
  (congrArg (fun slot : L => ((q.b * q.d) * (slot * (q.b * q.d)))) (rightAlt q q.a
      q.d)).symm.trans (s1086 q)

private theorem s1088 :
    ((q.a * (q.d * q.d)) * q.b) = (q.a * (q.b * ((q.d * ((loopInv q.b) * q.d)) * q.b))) :=
  (congrArg (fun slot : L => (slot * q.b)) ((s815 q).symm)).symm.trans (MoufangLoop.moufang_right
      q.b (q.d * ((loopInv q.b) * q.d)) q.a)

private theorem s1089 :
    (q.a * (q.d * (q.b * q.d))) = (q.a * (q.b * ((q.d * ((loopInv q.b) * q.d)) * q.b))) :=
  (s812 q).symm.trans (s1088 q)

private theorem s1090 :
    (q.a * (q.d * (q.b * q.d))) = (q.a * (q.b * (q.d * ((loopInv q.b) * (q.d * q.b))))) :=
  (s1089 q).trans (congrArg (fun slot : L => (q.a * (q.b * slot))) (s3 q q.d (loopInv q.b) q.b))

private theorem s1091 :
    (q.a * (q.b * (q.d * ((loopInv q.b) * (q.b * q.d))))) = (q.a * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (q.a * (q.b * (q.d * ((loopInv q.b) * slot))))) ((s1039
      q).symm)).symm.trans ((s1090 q).symm)

private theorem s1092 :
    (q.a * (q.b * (q.d * q.d))) = (q.a * (q.d * (q.b * q.d))) :=
  (congrArg (fun slot : L => (q.a * (q.b * (q.d * slot)))) (loopInv_mul_cancel_left q.b
      q.d)).symm.trans (s1091 q)

private theorem s1093 :
    ((q.a * (q.b * (q.d * q.d))) * q.d) = (q.a * q.b) :=
  (congrArg (fun slot : L => (slot * q.d)) ((s1092 q).symm)).symm.trans (s839 q)

private theorem s1094 :
    ((q.a * (q.d * q.d)) * (q.d * q.b)) = (q.a * q.b) :=
  (s1085 q q.a q.b).symm.trans (s1093 q)

private theorem s1095 :
    ((q.a * (q.d * q.d)) * (q.b * q.d)) = (q.a * q.b) :=
  (congrArg (fun slot : L => ((q.a * (q.d * q.d)) * slot)) ((s1039 q).symm)).symm.trans (s1094 q)

private theorem s1096 :
    ((q.b * q.d) * (q.a * q.b)) = (q.b * (q.d * (q.a * q.b))) :=
  (congrArg (fun slot : L => ((q.b * q.d) * slot)) (s1095 q)).symm.trans (s1087 q)

private theorem s1097 : ((q.d * q.a) * q.b) = (q.d * (q.a * q.b)) :=
  (((s87 q q.d q.a q.b).symm).trans ((congrArg (fun slot : L => ((loopInv q.b) * slot)) (s1096
      q)).trans ((loopInv_mul_cancel_left q.b (q.d * (q.a * q.b))).trans (Eq.refl (q.d * (q.a *
      q.b))))))

theorem commuteA : (q.d * q.a) = (q.a * q.d) := s1076 q

theorem commuteB : (q.d * q.b) = (q.b * q.d) := s1078 q

theorem associateCA : ((q.c * q.a) * q.d) = (q.c * (q.a * q.d)) := s699 q

theorem interchangeCB : (q.d * (q.c * q.b)) = (q.c * (q.d * q.b)) := s1022 q

theorem associateAB : ((q.d * q.a) * q.b) = (q.d * (q.a * q.b)) := s1097 q

theorem cube : (q.d * (q.d * q.d)) = (1 : L) := s1077 q

end Doro.AssociatorCertificate
