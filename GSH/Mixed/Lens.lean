module

public import GSH.Mixed.Actual

@[expose] public section

/-!
A finite index for the whole interval action. All values on
the input side are bounded by the phase threshold, and all
end offsets by the trim bound. In particular the order m of
the action contributes only a residue and the tiny test.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section

structure Stamp (d : Nat) where
  q : Fin (d+1)
  i : Fin (3*d+1)
  near : Bool
  preview : Fin (3*d+1)
  anchor : Fin (3*d+1)
  state : Kind
  offset : Option (Fin (3*d+2))

theorem Stamp.listed (d : Nat) : Listed (Stamp d) := by
  have one := Listed.fin (3*d+1)
  apply Stages.listed_inj ((Listed.fin _).prod (one.prod (PacketSpec.bools.prod (one.prod
    (one.prod (Kind.listed.prod (Listed.fin _).opt))))))
    (fun t => (t.q,t.i,t.near,t.preview,t.anchor,t.state,t.offset))
  rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩
  simp

namespace Meter

variable {α M V : Type} {g : RawScale} {R : Raw α g} {K : Geom.Control R}
variable (Y : Meter K) (p r : Plan)

def sign (K : Geom.Control R) (p : Plan) : Stamp g.d where
  q := clamp g.d p.q
  i := clamp (3*g.d) p.i
  near := p.near
  preview := clamp (3*g.d) (p.n-p.w)
  anchor := clamp (3*g.d) (p.n-p.b)
  state := K.kind p.n
  offset := if (K.kind p.n).right then some (clamp (3*g.d+1) (K.trim p.n)) else none

abbrev Code := Stamp g.d × Fin Y.m × Option (Fin (Y.cut+1))

theorem codes : Listed Y.Code :=
  (Stamp.listed g.d).prod ((Listed.fin _).prod (Listed.fin _).opt)

def code : Y.Code :=
  (sign K p,⟨p.n%Y.m,Nat.mod_lt _ (by have := Y.short;omega)⟩,
    (Y.tiny p.n).map (clamp Y.cut))

theorem exact_tiny (n : Nat) :
    ((Y.tiny n).map (clamp Y.cut)).map Fin.val=Y.tiny n := by
  unfold tiny
  split
  next h => exact congrArg some (clamp_ok h)
  next => rfl

variable {p r Y}
theorem reports (a : p.Good K) (b : r.Good K) (e : Y.code p=Y.code r) :
    Y.Reports p r := by
  have z : sign K p=sign K r := congrArg Prod.fst e
  have atmost {p : Plan} (ok : p.Good K) : p.n-p.b≤3*g.d := by
    have := ok.trim
    have := ok.left
    omega
  have state : K.kind p.n=K.kind r.n := congrArg Stamp.state z
  have h : ((Y.tiny p.n).map (clamp Y.cut)).map Fin.val=
      ((Y.tiny r.n).map (clamp Y.cut)).map Fin.val :=
    congrArg (fun x => x.2.2.map Fin.val) e
  rw [Y.exact_tiny,Y.exact_tiny] at h
  apply Reports.mk
  · have t := congrArg (fun x => x.q.val) z
    simpa only [sign,clamp_ok a.small,clamp_ok b.small] using t
  · have t := congrArg (fun x => x.i.val) z
    simpa only [sign,clamp_ok a.trim.1,clamp_ok b.trim.1] using t
  · exact congrArg Stamp.near z
  · have t := congrArg (fun x => x.preview.val) z
    simpa only [sign,clamp_ok a.trim.2,clamp_ok b.trim.2] using t
  · have t := congrArg (fun x => x.anchor.val) z
    simpa only [sign,clamp_ok (atmost a),clamp_ok (atmost b)] using t
  · intro k
    have t := congrArg Stamp.offset z
    simp only [sign,←state,k,ite_true,Option.some.injEq] at t
    simpa only [clamp,Nat.min_comm] using congrArg Fin.val t
  · exact state
  · exact congrArg (fun x => x.2.1.val) e
  · exact h

end Meter
end
end GSH.Mixed.Cold
