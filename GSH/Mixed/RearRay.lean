module

public import GSH.Mixed.RearWest

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}

open Mix.Microscopic
variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}

namespace Late
variable (h : Late F t t' l l')
include h

theorem right_letter {z : Int} (lo : (l:Int)≤z) :
    High.line R.letter (letters t) z=
      High.line R.letter (letters t') (z+((l':Int)-l)) := by
  obtain ⟨b,c,w,rfl,rfl,rfl,rfl,_⟩ := h
  unfold headAt at lo ⊢
  rw [letters_append,letters_append]
  simp only [High.line]
  rw [List.getElem?_append_right (by omega : (letters b).length≤z.toNat),
      List.getElem?_append_right (by omega : (letters c).length ≤
        (z+(((letters c).length:Int)-(letters b).length)).toNat)]
  rw [show z.toNat-(letters b).length=
    (z+(((letters c).length:Int)-(letters b).length)).toNat-(letters c).length by omega]

theorem ray {z : Int} (lo : (l:Int)≤z) (u : Compass.ray lamp R.letter t z) :
    Compass.ray lamp R.letter t' (z+((l':Int)-l)) := by
  let q := (l':Int)-l
  rw [show z+((l':Int)-l)=q+z by omega,Compass.ray,←lamp.east]
  apply lamp.future _ _ _ _ u
  intro i low _
  unfold GSH.High.shift
  rw [Int.add_comm q]
  exact (h.right_letter (by omega)).symm

theorem next_ray {x y : Int} (lo : (l:Int)≤x)
    (u : Next (Compass.ray lamp R.letter t) x y) :
    Next (Compass.ray lamp R.letter t') (x+((l':Int)-l)) (y+((l':Int)-l)) := by
  have := u.2.1
  refine ⟨h.ray (by omega) u.1,by omega,?_⟩
  intro i e low
  have v := h.symm.ray (by omega) e
  have := u.2.2 _ v (by omega)
  omega

end Late

theorem Late.dawn (h : Late F (erase w) (erase v) l l')
    {label : D₀.E.Mark}
    (lo : l≤i) (e : i+l'=i'+l) (f : j+l'=j'+l)
    (ok : Almanac.Daybreak (B:=lamp) (D:=D₀) Z s.δ R.letter label w i j) :
    Almanac.Daybreak (B:=lamp) (D:=D₀) Z s.δ R.letter label v i' j' := by
  obtain ⟨k,n,a,y⟩ := ok
  have z := n.2.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show l≤k by omega)
  have yes := h.next_ray (by omega) n
  rw [show (i:Int)+((l':Int)-l)=i' by omega,
    show ((l+m:Nat):Int)+((l':Int)-l)=((l'+m:Nat):Int) by omega] at yes
  refine ⟨_,yes,by omega,?_⟩
  unfold Almanac.Tag at y ⊢
  rwa [show ((l'+m:Nat):Int)-i'=((l+m:Nat):Int)-i by omega]

end
end GSH.Mixed.Cold

