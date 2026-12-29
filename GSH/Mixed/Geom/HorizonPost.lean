module

public import GSH.Mixed.Geom.HorizonPick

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

variable {lamp : GSH.Orbit.Lamp α} {Z : D₀.E.Coarse lamp.k}
    {σ : Echo U}



namespace Horizon
variable (h : Horizon E w v q q' j j' l l' r r')
include h

theorem raw_post (pos : (F.changed w).next q<i) (align : i+j'=i'+j)
    (live : i<(F.line (erase w)).bound) (mark : (F.line (erase w)).post i) :
    (F.line (erase v)).post i' := by
  have eq := h.root
  have stop := h.roads.stops
  change i<(F.changed w).bound at live
  have late : q<i := Nat.lt_trans ((F.changed w).next_adv _) pos
  have far : q'<i' := Nat.lt_of_lt_of_le ((F.changed v).next_adv _) (by omega)
  have e : (F.changed w).post i=(F.changed v).post i' := by
    have a := h.roads.same.post (i-(F.changed w).next q) (by omega)
      (by unfold Line.suffix;dsimp;omega)
    change (F.changed w).post ((F.changed w).next q+(i-(F.changed w).next q))=
      (F.changed v).post ((F.changed v).next q'+(i-(F.changed w).next q)) at a
    rwa [Nat.add_sub_of_le (Nat.le_of_lt pos),
      show (F.changed v).next q'+(i-(F.changed w).next q)=i' by omega] at a
  have lft : (F.changed w).post i=(F.line (erase w)).post i :=
    (h.oldPending.after _).post _ late live
  have rgt : (F.changed v).post i'=(F.line (erase v)).post i' :=
    (h.newPending.after _).post _ far
      (by change i'<(F.changed v).bound;omega)
  rw [←rgt,←e,lft]
  exact mark

theorem first_pick (known : a'.Known L (erase v)) (after : q'<a'.output)
    (reg : a'.Writes) (at₀ : a'.output<(F.changed v).next q') :
    (F.line (erase v)).pick a'.output=(F.changed v).next q' := by
  have early := (search (F.line (erase v)).site (F.line (erase v)).bound a'.output).least _
    (Nat.le_of_lt at₀) h.roads.right.1 h.roads.right.alive.2
  change (F.line (erase v)).pick a'.output≤_ at early
  have live := Nat.lt_of_le_of_lt early h.roads.right.1
  have paid := known.post h.new.ok (F:=F) live
  have p := paid.2.2 reg
  have low := (F.line (erase v)).must live p q' (Nat.lt_trans after paid.1)
  have e : (F.changed v).next q'=(F.line (erase v)).next q' :=
    (h.newPending.after _).successor (Nat.le_refl q')
  exact Nat.le_antisymm early (by rw [e];exact low)


theorem log {o : Cached p M V} (pos : (F.changed w).next q≤i) (align : i+j'=i'+j)
    (entry : F.readPost (erase w) i=some o) :
    F.readPost (erase v) i'=some (Transport.post ((j':Int)-j) o) := by
  obtain ⟨_,live,mark,a,k,reg,low,e,rfl⟩ := Almanac.post_valid entry
  have pick : (F.line (erase w)).pick a.output<(F.line (erase w)).bound := e.symm ▸ live
  have after : q<a.output := by
    apply Nat.lt_of_not_ge
    intro bad
    have le := (search (F.line (erase w)).site (F.line (erase w)).bound a.output).least _
      bad h.old.here.1 h.old.here.alive.2
    change (F.line (erase w)).pick a.output≤q at le
    have := (F.changed w).next_adv q
    omega
  obtain ⟨c,g,d₀,right⟩ := h.translate k (Nat.le_of_lt after)
  have w₀ := d₀.writes.mp reg
  have stop : (F.line (erase w)).bound+j'=(F.line (erase v)).bound+j := by
    change (F.changed w).bound+j'=(F.changed v).bound+j
    have := h.roads.stops
    have := h.root
    omega
  have bound : i'<(F.line (erase v)).bound := by omega
  have hi := (k.post h.old.ok pick).2.1
  have eq := d₀.output
  have p : (F.line (erase v)).pick c.output=i' := by
    rcases Nat.eq_or_lt_of_le pos with at₀|later
    · rw [show i'=(F.changed v).next q' by have := h.root;omega]
      exact h.first_pick g right w₀ (by have := h.root;omega)
    exact post_pick h.new.ok g bound (by omega) (by omega)
      (h.raw_post later align live mark)
  rw [←p,d₀.cache]
  exact Almanac.post_exact h.new.ok g w₀ (by rwa [p])

theorem post (pos : (F.changed w).next q≤i) (align : i+j'=i'+j) :
    F.readPost (erase v) i'=(F.readPost (erase w) i).map (Transport.post ((j':Int)-j)) := by
  cases e : F.readPost (erase w) i with
  | some o => exact h.log pos align e
  | none =>
    cases k : F.readPost (erase v) i' with
    | some d =>
      have := h.symm.log (by have := h.root;omega) align.symm k
      rw [e] at this
      contradiction
    | none => rfl

end Horizon
end
end GSH.Mixed.Cold
