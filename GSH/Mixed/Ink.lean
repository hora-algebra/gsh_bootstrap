module

public import GSH.Mixed.Taken

@[expose] public section

/-!
The extra heading of §25, chosen before the late geometric
parameters. A short raw list is represented by a function giving
its answers to all weak queries. Previous proposals are represented
by a relation on bounded records with the same type of answer
function as a parameter. Neither field has an index for a late
position or for an arithmetic trial.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open GSH.Mixed.PacketSpec GSH.Pay Hot
open GSH.Stages (listed_inj listed_pi)
open scoped Classical
noncomputable section
variable {M V : Type} {p : Param} {U : Beacon.Tables p}

abbrev Tick (p : Param) := Fin (capacity p+1)
abbrev Echo (U : Beacon.Tables p) := Tick p → U.Answers

abbrev StoredOrder (p : Param) (M V : Type) :=
  Residual p M V ⊕ (HAction p M V × HName p) ⊕ LowPlan p M V

def StoredOrder.plan : StoredOrder p M V → Option (Mandate p M V)
  | .inl o => o.remaining.map Ticket.plan
  | .inr (.inl a) => some (.high a.1 a.2.goal)
  | .inr (.inr z) => some (.low z 0 z.goal)

structure EarlierOrder (p : Param) (M V : Type) where
  role : Control.Role
  age : Tick p
  finish : Tick p
  start : Tick p
  life : Tick p
  sender : Row p
  terms : StoredOrder p M V
  debt : M → V

structure Ink (U : Beacon.Tables p) (M V : Type) where
  current : V
  forecast : Tick p → Field p → Prop
  cache : Stored p M V
  raw : Echo U
  queue : Echo U → EarlierOrder p M V → Prop

theorem EarlierOrder.listed (p : Param) (hm : Listed M) (hv : Listed V) :
    Listed (EarlierOrder p M V) := by
  have ticks : Listed (Tick p) := Listed.fin _
  have roles : Listed Control.Role :=
    ⟨[.old,.visit,.slot],by intro x;cases x <;> simp⟩
  have orders : Listed (StoredOrder p M V) := sum_listed (Residual.listed p hm hv)
    (sum_listed ((hAction p hm hv).prod (hName p)) (lowPlan p hm hv))
  apply listed_inj (roles.prod (ticks.prod (ticks.prod (ticks.prod (ticks.prod
    ((row p).prod (orders.prod (listed_pi hm (fun _ => hv)))))))))
    (fun a => (a.role,a.age,a.finish,a.start,a.life,a.sender,a.terms,a.debt))
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩;simp

theorem Ink.listed (U : Beacon.Tables p) (hm : Listed M) (hv : Listed V) :
    Listed (Ink U M V) := by
  have slots := listed_pi (Listed.fin (capacity p+1)) (fun _ => listed_pi (field p) (fun _ => props))
  have cache := Register.listed p.L (Content.listed p hm hv)
  have echo : Listed (Echo U) := listed_pi (Listed.fin _) (fun _ => U.listed)

  have orders := listed_pi echo (fun _ => listed_pi (EarlierOrder.listed p hm hv) (fun _ => props))
  apply listed_inj (hv.prod (slots.prod (cache.prod (echo.prod orders))))
    (fun a => (a.current,a.forecast,a.cache,a.raw,a.queue))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩;simp

theorem Ink.nonempty (U : Beacon.Tables p) (M : Type) (hv : Nonempty V) :
    Nonempty (Ink U M V) :=
  ⟨Classical.choice hv,fun _ _ => False,fun _ => none,fun _ _ => False,fun _ _ => False⟩

end
end GSH.Mixed.Cold
