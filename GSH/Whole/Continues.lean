module

public import GSH.Whole.Switch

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

open Geom Geom.Tape Mixed.Cold
variable {D X Fields : Type} {d : Nat}
    {Q : Inquiry (Symbol A M D d) Fields V} {read : Q.Reader}
    {door : Interface read X}
    {z₁ z₂ : read.Display}
    {w₁ w₂ : Wire A M D X d}
    {l r : Geom.Tape A M D d}

theorem last_shared {U : Type} (l r t : List U) (ok : t≠[]) :
    (l++t).getLast?=(r++t).getLast? := by
  rw [List.getLast?_append,List.getLast?_append]
  cases e : t.getLast? with
  | none => exact False.elim (ok (List.getLast?_eq_none_iff.mp e))
  | some a => rfl

theorem blocked (no : (cutSeal w₁).2≠[]) : Through (cutSeal w₁).1 := by
  rcases through_or_clear w₁ with e|e
  · exact e
  exact False.elim (no (by rw [noSeal e]))

theorem continue_eq (outside : Wire.external w₁=Wire.external w₂)
    (unread : (cutSeal w₁).2=(cutSeal w₂).2)
    (ending : (l++Wire.bare (cutSeal w₁).1).getLast?=(r++Wire.bare (cutSeal w₂).1).getLast?)
    (value : (read.pass T z₁ (Wire.bare (cutSeal w₁).1)).2=
             (read.pass T z₂ (Wire.bare (cutSeal w₂).1)).2) :
    (door.walk T z₁ w₁).2=(door.walk T z₂ w₂).2 := by
  have ends : Wire.external (cutSeal w₁).1=Wire.external (cutSeal w₂).1 := by
    apply List.append_cancel_right (bs:=Wire.external (cutSeal w₂).2)
    rw [←Wire.external_append (cutSeal w₂).1,combined,←unread,←Wire.external_append,combined]
    exact outside
  rw [←combined w₁,←combined w₂,door.walk_append,door.walk_append,unread]
  by_cases endAt : (cutSeal w₂).2=[]
  · rw [endAt,door.walk_nil,door.walk_nil,door.first,door.first,Wire.cut,Wire.cut]
    exact value
  rw [wired (door:=door) (blocked (by rwa [unread])) (blocked endAt) ending ends value]

end
end GSH.Whole
