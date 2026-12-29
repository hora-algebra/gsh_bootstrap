module

public import GSH.Whole.Continues
public import GSH.Mixed.Geom.WireMeet

@[expose] public section

set_option autoImplicit false
namespace GSH.Whole
open GSH.Avoider GSH.Pay GSH.Mixed GSH.Mixed.Trial
open scoped Classical
noncomputable section

variable {A V I K S N M : Type} {g : RawScale} {R : Raw A g}
    {w u z : Word A} {a : Region}
    {T : Action A M V} {E : Engine N K S M V}
    {root : Word A → Cursor K S}

open Geom Geom.Tape Mixed.Cold GSH.Joining
variable {D X Fields : Type}
    {Q : Inquiry (Symbol A M D g.d) Fields V} {read : Q.Reader}
    {door : Interface read X}
    {z₁ z₂ : read.Display}
    {w₁ w₂ : Wire A M D X g.d}
    {l r : Geom.Tape A M D g.d}
    {L i j : Nat} {s : GSH.Sites.Scale} {C : Code A M}
    {F : Almanac T R s C L D}

theorem resumeAt (met : WireMeet F w₁ w₂ l r i j)
    (room : i<headAt (openedTape l w₁))
    (value : (read.pass T z₁ (Wire.bare (cutSeal w₁).1)).2=
             (read.pass T z₂ (Wire.bare (cutSeal w₂).1)).2) :
    (door.walk T z₁ w₁).2=(door.walk T z₂ w₂).2 := by
  apply continue_eq (l:=l) (r:=r) met.outside met.unread _ value
  change (openedTape l w₁).getLast?=(openedTape r w₂).getLast?
  obtain ⟨left,right,t,u,v,e,_,_⟩ := met.same
  rw [u,v]
  apply last_shared
  rintro rfl
  rw [u,List.append_nil,e] at room
  exact Nat.lt_irrefl _ room

end
end GSH.Whole
