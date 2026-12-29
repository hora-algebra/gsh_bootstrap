module

public import GSH.Compare.Read
public import GSH.LowPulse.Block

@[expose] public section

/-!
A bounded early card. It can specify the result, the exact
splittings in the early cells, and the two tests "all high"
on the additional cells. On the low mode they are needed
for the small-remainder check.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

open Stages

def hasTruth : Listed Prop :=
  listed_inj Multiple.bools (fun p : Prop => decide p)
    (fun _ _ h => propext (decide_eq_decide.mp h))

theorem Flags.listed : Listed Flags := by
  have t := hasTruth
  exact listed_inj (t.prod (t.prod (t.prod (t.prod (t.prod t)))))
    (fun b : Flags => (b.west,b.east,b.someL,b.noneL,b.someR,b.noneR))
    (by rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩;simp)

abbrev Bounded (b : Int) := {i : Int // Signed b i}

theorem bounded (b : Int) : Listed (Bounded b) := by
  let f : Bounded b → Fin (b+b).toNat := fun p =>
    ⟨(p.val+b).toNat,by have := p.property;unfold Signed at this;omega⟩
  apply listed_inj (Listed.fin _) f
  intro x y h
  have e : (x.val+b).toNat=(y.val+b).toNat := congrArg Fin.val h
  have u := x.property
  have v := y.property
  unfold Signed at u v
  apply Subtype.ext
  omega

structure Card (D E G : Type) where
  left : Recipe D E G → Bounded B
  right : Recipe D E G → Bounded B
  flags : Flags
  topLeft : Prop
  topRight : Prop

namespace Card

theorem listed (hd : Listed D) (he : Listed E) (hg : Listed G) : Listed (Card D E G) := by
  have b : Listed (Recipe D E G → Bounded B) :=
    listed_pi (recipes hd he hg) (fun _ => bounded _)
  exact listed_inj (b.prod (b.prod (Flags.listed.prod (hasTruth.prod hasTruth))))
    (fun c : Card D E G => (c.left,c.right,c.flags,c.topLeft,c.topRight))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩;simp)

variable (c : Card D E G)
def total (r : Recipe D E G) := (c.left r).val+(c.right r).val
def read (r : Report D E G) := resolve c.total c.flags r
end Card

def ful (a : Book D E G T) (z : Word D E G T) (s : Slot D E G T) :=
  z s=a.radix s-1

def roofL (a : Book D E G T) (z : Word D E G T) :=
  (∀ j, ful a z (.east j)) ∧ ful a z .flip

def roofR (a : Book D E G T) (z : Word D E G T) :=
  (∀ j, ful a z (.west j)) ∧ ful a z .home ∧ ful a z .void

def roof (a : Book D E G T) (z : Word D E G T) := ∀ s, ful a z s

def fullCard (c : Card D E G) := (∀ r, c.total r=B-1) ∧ c.topLeft ∧ c.topRight

theorem top {a : Book D E G T} {z : Word D E G T} :
    roof a z ↔ (∀ r, first z r=B-1) ∧ roofL a z ∧ roofR a z := by
  constructor
  · intro u
    exact ⟨fun r => u (.base r),⟨fun j => u (.east j),u .flip⟩,
      fun j => u (.west j),u .home,u .void⟩
  · rintro ⟨u,⟨v,b⟩,w,h,f⟩ s
    cases s with
    | base r => exact u r
    | east j => exact v j
    | west j => exact w j
    | home => exact h
    | flip => exact b
    | void => exact f

end
end GSH.Compare

