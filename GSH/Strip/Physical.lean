module

public import GSH.Strip.Decode
public import GSH.Dispatch.Direct

@[expose] public section

/-! A genuine contact anywhere in the short strip supplies
both readings at the first mark. -/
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
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}

theorem west (arm : S.B.west a x) (lo : z₀≤u₀) (hi : u₀≤z₀+w)
    (place : u₀=s₀+x+e*step)
    (eq : α%step=(z₀-s₀)%step) : Left S step w α a := by
  refine ⟨_,arm,u₀-z₀,by omega,by omega,?_⟩
  rw [Int.add_emod,eq,←Int.add_emod,
    show z₀-s₀+(u₀-z₀)=x+e*step by omega,Int.add_mul_emod_self_right]

theorem east (arm : S.F.R c y) (l : 0≤e) (h : e≤1)
    (period : F.P.N*F.P.D=S.F.N)
    (lo : (r:Int)≤u₀) (hi : u₀≤r+w)
    (near : (r:Int)+F.P.N*F.P.D<x+F.P.B ∧ x+F.P.N*F.P.D<r+F.P.B)
    (eq : y=top (F.P.N*F.P.D) (F.grid t) x-1-u₀+P.D*e) :
    Right S w (F.seam t r) c := by
  obtain ⟨k,d,eq₀,lo₀,hi₀⟩ := (F.grid_ok t).drift near
  refine ⟨_,_,arm,l,h,d+(u₀-r),by omega,by omega,?_⟩
  rw [←period,eq,show top (F.P.N*F.P.D) (F.grid t) x-1-u₀+P.D*e-P.D*e+
    (d+(u₀-r))=F.seam t r+(-k)*(F.P.N*F.P.D) by
      rw [Int.neg_mul]; unfold Almanac.seam top;omega,Int.add_mul_emod_self_right]

def decode (S : Dispatch.Station K P) (step w α β : Int) (h : H) :
    Option (Station.Intent (p:=p) (M:=M) (V:=V) H) :=
  if a : ∃ a, Left S step w α a then
    if c : ∃ c, Right S w β c then
      some (cross (S.read a.choose) (S.read c.choose) (some h))
    else none
  else none

theorem decode_eq (size : Sized S step w) (l : Left S step w α a) (q : Right S w β c)
    (h : H) :
    decode S step w α β h=some (cross (S.read a) (S.read c) (some h)) := by
  have k := Exists.intro _ l
  have y := Exists.intro _ q
  rw [decode,dite_eq_left k,dite_eq_left y,left_eq size k.choose_spec l,right_eq size y.choose_spec q]

end
end GSH.Strip
