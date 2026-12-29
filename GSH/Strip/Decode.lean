module

public import GSH.Survey.Policy
public import GSH.Pinning.Separation

@[expose] public section

/-! Recovering the left and right commands at a short strip
of possible marked contacts. A single residue of the distance
to the mark handles both shifted and unshifted contacts. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}

def Left (S : Dispatch.Station K P) (step w α : Int) (a : S.tag) :=
  ∃ x, S.B.west a x ∧ Close step w α x

def Right (S : Dispatch.Station K P) (w β : Int) (c : S.tag) :=
  ∃ y e : Int, S.F.R c y ∧ 0≤e ∧ e≤1 ∧ Close S.F.N (w+2) (y-P.D*e) β

structure Sized (S : Dispatch.Station K P) (step w : Int) : Prop where
  nonneg : 0≤w
  large : S.F.N+2*w≤step
  gap : 2*w+9≤P.δ

theorem same (e : a.1=a'.1) : S.read a=S.read a' := by
  simp only [Station.read,Station.cmd,S.B.info,e]

theorem left_eq (bound : Sized S step w)
    (v : Left S step w α a) (h : Left S step w α a') : S.read a=S.read a' := by
  obtain ⟨x,y,d⟩ := v
  obtain ⟨x',y',d'⟩ := h
  have l : 0<x ∧ 1000*x<S.F.N := S.B.leftShort y.1
  have r : 0<x' ∧ 1000*x'<S.F.N := S.B.leftShort y'.1
  have := bound.gap
  have := bound.nonneg
  have := bound.large
  have close := d.symm.trans d'
  have ne : -(w+w)≤x'-x := Int.le_of_not_gt fun bad =>
    close.excluded (by omega) (by omega)
  have hi : x'-x≤w+w := Int.le_of_not_gt fun bad =>
    close.symm.excluded (by omega) (by omega)
  apply same
  apply S.B.westCoarse (j:=0) (w:=2*w+2) y.1 y' (by decide) (by decide) (by omega) (by omega)
  rw [Int.mul_zero,Int.add_zero]
  exact ⟨x'-x,by omega,by omega,by rw [show x+(x'-x)=x' by omega]⟩

theorem right_eq (bound : Sized S step w)
    (v : Right S w β c) (h : Right S w β c') : S.read c=S.read c' := by
  obtain ⟨y,e,r,lo,hi,g⟩ := v
  obtain ⟨z,f,u,l,k,q⟩ := h
  have := bound.gap
  have := bound.nonneg
  apply same
  apply S.B.eastCoarse (j:=f-e) (w:=2*w+4) r u (by omega) (by omega) (by omega) (by omega)
  have b := (g.trans q.symm).add_right (P.D*f)
  rw [Int.sub_add_cancel,show y-P.D*e+P.D*f=y+P.D*(f-e) by rw [Int.mul_sub]; omega] at b
  rw [show 2*w+4=w+2+(w+2) by omega]
  exact b

end
end GSH.Strip
