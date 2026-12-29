module

public import GSH.Service.Designation

@[expose] public section

/-!
The two scalar values at an actual letter gap. The high
visit uses the corrected distance. A low left alone can use
the uncorrected one and recover its actual high response.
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
namespace Almanac
variable (B : Board K H Y g.d)
    {t t' : Tape A M Y g.d} {i j a : Nat}
open Mix.Tiles

def grid (t : Tape A M Y g.d) :=
  F.P.grid (F.o t) (ticks s C (Tape.observed T R t) (headAt t))

def seam (t : Tape A M Y g.d) (i : Nat) := top (F.P.N*F.P.D) (F.grid t) i-1-i

theorem grid_ok (t : Tape A M Y g.d) : Valid (F.P.N*F.P.D) F.P.B (F.grid t) :=
  F.P.valid _ _

theorem seam_marked : Marked F.seam := by
  let W := Sweep.marks T R s C F.ha F.hm (D:=Y)
  have reg := Sample.regular F.P W F.residue
  have ready (t : Tape A M Y g.d) (i : Nat) :
      F.grid t i=Sample.display F.P i (Sample.live F.P W F.o t i) i :=
    Sample.ready F.P W (fun t _ _ a b => Sweep.spacing T R s C F.ha F.hm t a b) t i
  apply (reg.two (Marked.position (Sample.positive F.P)) Prod.mk).by_equal
  intro t i u j _ _ e
  obtain ⟨e,h⟩ := Prod.mk.inj e
  have q := Sample.transport F.P h (Sample.live F.P W F.o t i) i
  rw [show (i:Int)+(j-i)=j by omega,←ready,e,←ready] at q
  simp only [seam,top,q,Tile.move]
  omega

theorem seam_same (past : SamePast t t' j) (one : Tape.WellFormed L t)
    (two : Tape.WellFormed L t') (atSite : (F.line t).site j) (live : j<(F.line t).bound)
    (early : i+s.δ+299*s.R≤j) :
    F.seam t i=F.seam t' i := by
  have q : F.grid t i=F.grid t' i :=
    Timeline.settled_grid (A:=F.actual _ one) (B:=F.actual _ two)
      (P:=F.P) (o:=F.o t) (o':=F.o t') (p:=i) past live rfl rfl atSite early (Nat.le_add_right _ _)
  simp only [seam,top,q]

theorem named {x y e : Int} {a : S.tag} (r : S.F.R a y)
    (l : 0≤e) (h : e≤1) (period : F.P.N*F.P.D=S.F.N)
    (near : (i:Int)+F.P.N*F.P.D<x+F.P.B ∧ x+F.P.N*F.P.D<i+F.P.B)
    (eq : y=top (F.P.N*F.P.D) (F.grid t) x-1-i+P.D*e) :
    East.read S (F.seam t i)=some (Dispatch.last (S.read a)) := by
  obtain ⟨k,w,a,b,c⟩ := (F.grid_ok t).drift near
  apply East.predicted (j:=k) r l h b c
  rw [←period,eq]
  unfold seam top
  omega

end Almanac
end
end GSH.Mixed.Cold
