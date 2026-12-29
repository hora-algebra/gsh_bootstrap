module

public import GSH.Service.Continuity
public import GSH.Pinning.Separation

@[expose] public section

/-!
Single-U arithmetic. No test of the right word, terminal screen,
or hardware is needed to disambiguate this projected primary.
Only the end of the tile at the exposed position is sampled.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
variable (F : Almanac T R s C L Y) (S : Station K P)

namespace East
variable {S} {a v : S.tag} {z y : Int}

def Names (S : Station K P) (z : Int) (a : S.tag) :=
  ∃ y e : Int, S.F.R a y ∧ 0≤e ∧ e≤1 ∧ GSH.Close S.F.N 1 (y-P.D*e) z

theorem unique (one : Names S z a) (two : Names S z v) : a=v := by
  obtain ⟨y,e,r,lo,hi,g⟩ := one
  obtain ⟨w,f,u,l,h,k⟩ := two
  apply S.B.eastFine (j:=f-e) r u (by omega) (by omega)
  have b := (g.trans k.symm).add_right (P.D*f)
  rw [Int.sub_add_cancel,show y-P.D*e+P.D*f=y+P.D*(f-e) by rw [Int.mul_sub]; omega] at b
  obtain ⟨ε,x,d,t⟩ := b
  exact ⟨ε,by omega,by omega,t⟩

def read (S : Station K P) (z : Int) :=
  if h : ∃ a, Names S z a then some (Dispatch.last (S.read h.choose)) else none

theorem exact (h : Names S z a) : read S z=some (Dispatch.last (S.read a)) := by
  have e := Exists.intro _ h
  rw [read,dite_eq_left e,unique e.choose_spec h]

theorem predicted {e j ε : Int} (r : S.F.R a y) (l : 0≤e) (h : e≤1)
    (lo : -1≤ε) (hi : ε≤1) (eq : z=y-P.D*e+j*S.F.N+ε) :
    read S z=some (Dispatch.last (S.read a)) := by
  apply exact
  refine ⟨y,e,r,l,h,ε,lo,hi,?_⟩
  rw [eq,show y-P.D*e+j*S.F.N+ε=y-P.D*e+ε+j*S.F.N by omega,Int.add_mul_emod_self_right]

end East
end
end GSH.Mixed.Cold
