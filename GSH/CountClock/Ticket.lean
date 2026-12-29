module

public import GSH.CountClock.Plan

@[expose] public section

/-!
All information in Ticket is finite before either reporting
stage. The extra field is arbitrary. In particular no primary
or auxiliary entry depends on the future number of copies.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}


structure Ticket (p : Plan E H X) (D U : Type) where
  extras : U
  core : Compare.Bounded p.W
  seed : Compare.Bounded p.W
  cap : Compare.Bounded 100001
  mode : Mode
  far : Bool
  card : Compare.Card D E Group

namespace Ticket
variable (t : Ticket p D U)

abbrev n₀ := t.core.val%p.W
abbrev first := t.seed.val
abbrev last := t.n₀-t.first

theorem reduced : t.n₀%p.W=t.n₀ := Int.emod_emod ..
theorem positive : Digit p.W t.n₀ :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt p.wp),Int.emod_lt_of_pos _ p.wp⟩

theorem listed (hd : Listed D) (he : Listed E) (hu : Listed U) (p : Plan E H X) :
    Listed (Ticket p D U) := by
  have modes : Listed Mode := ⟨[.ordinary,.tiny,.borrow],by intro i;cases i <;> simp⟩
  have b := Compare.bounded p.W
  have c₀ := Compare.bounded 100001
  have cards := Compare.Card.listed hd he (Listed.fin 8)
  exact Stages.listed_inj
    (hu.prod (b.prod (b.prod (c₀.prod (modes.prod (Multiple.bools.prod cards))))))
    (fun t : Ticket p D U => (t.extras,t.core,t.seed,t.cap,t.mode,t.far,t.card))
    (by rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩;simp)

def ok (t : Ticket p D U) (v : Name D E H) :=
  p.demand v t.mode t.core.val t.first

theorem seed_ok (h : t.ok v₀) : Seed (p.passive v₀) p.W t.core.val t.first :=
  h.1.1

def trim (p : Plan E H X) (v : Name D E H) (t : Ticket p D U) : Int :=
  match v with
  | .inl _ => 0
  | .inr h => if p.priority h t.first then p.adjust h t.first else 0

theorem fit (p : Plan E H X) (v : Name D E H) (t : Ticket p D U) :
    Digit p.height (trim p v t) := by
  have z : Digit p.height 0 := ⟨Int.le_refl _,by have := p.high;omega⟩
  cases v with
  | inl _ => exact z
  | inr h =>
    simp only [trim]
    split
    · exact p.adjusted ‹_›
    · exact z

def ledger (p : Plan E H X) : Ledger.Plan
    (fun _ => Name D E H) (fun _ => Ticket p D U) X Group Color where
  high := p.origin
  group x := (p.informed x).1
  color x := (p.informed x).2
  trunc := p.height
  wide := p.high
  pad := trim p
  valid := fit p

end Ticket

abbrev Stock (p : Plan E H X) (D U : Type) (c : Nat) :=
  Ledger.Stock (Ticket.ledger (D:=D) (U:=U) p) c

theorem stock (p : Plan E H X) (hd : Listed D) (he : Listed E)
    (hh : Listed H) (hu : Listed U) (c : Nat) : Nonempty (Stock p D U c) :=
  Ledger.stocked _ (fun _ => (hd.prod he).sumType hh) (fun _ => Ticket.listed hd he hu p)
    (Listed.fin _) (Listed.fin _) c

end
end GSH.CountClock

