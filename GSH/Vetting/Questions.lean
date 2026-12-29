module

public import GSH.Vetting.West

@[expose] public section

set_option autoImplicit false
namespace GSH.Vetting
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues

variable {W : Control R} {pin : Pins W}
    {word word' : Word A} {o o' : Run A → Geom.Prior → Record D M V b Aux}
    {θ a' b₀ b' i' j' start finish start' finish' : Nat}
    {P₀ : Panel W word T t} {P₁ : Panel W word' T u} {pt : WellFormed L t} {pu : WellFormed L u}

variable (old : HighOrigin pin word o (F.actual t pt) start a b₀ finish i)
    (new : HighOrigin pin word' o' (F.actual u pu) start' a' b' finish' j)
    (read : EastReading F W word word' o o' t u b₀ b')
    (left : P₀.Actual o) (hit : Crossing pin P₀ a b₀)
    (right : P₁.Actual o') (pass : Crossing pin P₁ a' b')
    (pair : RoleMiddle L t u (W.coord word b₀) (W.coord word' b') i j P₀.ref P₁.ref)

variable {val : Page U b}
    (past : Stored F pin word o t i a b₀ costs val)
    (next : Stored F pin word' o' u j a' b' costs val)
    (atSite : EqAt U ((W.coord word' b':Int)-W.coord word b₀) i j)
    (ax : Axis F u (hidden pin word' o' T u a' b') j (arrivalAt F W word' u b' θ))
include old new read left hit right pass pair past next atSite ax

theorem mimic
    (ask : (panelScreen F pin word' o' u j a' b' θ costs).ask l' z')
    (side : l'=P₁.ref ∨ z'=P₁.ref) :
    ∃ l z, (panelScreen F pin word o t i a b₀ θ costs).ask l z ∧
      (l=P₀.ref ∨ z=P₀.ref) ∧
      ItemAt U ((W.coord word' b':Int)-W.coord word b₀)
        (l.item z).goal (l'.item z').goal := by
  have on : aim F t (hidden pin word o T t a b₀) i (arrivalAt F W word t b₀ θ) costs
      P₀.ref.output := .inl ⟨P₀,left,hit,rfl⟩
  obtain ⟨slot,u₁,u₂⟩ := ask
  rcases slot with ⟨k,rfl⟩|two
  · have e : l'=P₁.ref := side.elim id id
    subst l'
    exact ⟨_,_,⟨.inl ⟨pair.old.known,rfl⟩,on,on⟩,.inl rfl,solo pair.shift⟩
  rcases side with e|e
  · subst l'
    obtain ⟨z,one,move⟩ := pair.symm.pair two
    have aim₀ := (selection old new read left hit right pass one two move.symm
      (costs:=costs) (θ:=θ)).mpr u₂
    refine ⟨_,_,⟨.inr one,on,aim₀⟩,.inl rfl,double one two F.length_pos pair.shift.left ?_
        (by rw [pair.shift.opening]) (by rw [move.saved])⟩
    rw [move.symm.right]
    exact EqAt.move ..
  subst z'
  obtain ⟨l,one,u₃,k⟩ := regain left hit right pass pair past next atSite ax two u₁
  exact ⟨_,_,⟨.inr one,u₃,on⟩,.inr rfl,k⟩

theorem monitored
    (tested : (panelScreen F pin word o t i a b₀ θ costs).Central
      (hidden pin word o T t a b₀))
    (ask : (panelScreen F pin word' o' u j a' b' θ costs).ask l' z')
    (side : l'=P₁.ref ∨ z'=P₁.ref) :
    ¬Screen.check u L (panelScreen F pin word' o' u j a' b' θ costs).sees l' z' := by
  intro success
  obtain ⟨l,z,question,which,key⟩ :=
    mimic old new read left hit right pass pair past next atSite ax ask side
  have on : hidden pin word o T t a b₀ P₀.ref.output := ⟨_,left,hit,rfl⟩
  have on' : hidden pin word' o' T u a' b' P₁.ref.output := ⟨_,right,pass,rfl⟩
  have large : 3*g.d<L := by have := F.space.facts;omega
  apply tested l z question (by
    rcases which with rfl|rfl
    · exact .inl on
    exact .inr on)
  apply (checked (center pair.old on) question.1 which large).mpr
  have later := (checked (center pair.new on') ask.1 side large).mp success
  exact preserve (covers atSite (past.back.symm.trans next.back) _ _ _ _)
    (predictions old new read) key later

end
end GSH.Vetting
