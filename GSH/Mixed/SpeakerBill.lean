module

public import GSH.Mixed.SpeakerSuccess

@[expose] public section

/-! Moving the price to an endpoint on the full journal. -/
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

variable {o : Ticket p M V} {d₁ : Bid p M V} {e : EarlierOrder p M V}
    {θ : StoredOrder p M V} {role : Control.Role} {origin close anchor hit : Nat}
    {B₁ : Booklet p β D V}

variable {h i₀ key y₀ p₀ : Nat}
namespace Dossier


def bill (T : Action α M V) (w : Journal α M D d) (k j : Nat) (o : Ticket p M V) :
    Bid p M V :=
  ⟨o.plan,o.price (prod T (between (erase w) k j))⟩

theorem boundary_index (c : Canonical x) (e : FirstGap t i) :
    index (x++t) (headAt x+gap t i)=x.length+i := by
  by_cases v : gap t i=0
  · have f := e.eq
    rw [v,index_zero] at f
    rw [v,Nat.add_zero,c.index_eq,←f,Nat.add_zero]
  rw [index_later (by omega),Nat.add_sub_cancel_left,e.eq]

theorem boundary_cut (c : Canonical x) (e : FirstGap t i) (e' : FirstGap t j) :
    between (x++t) (headAt x+gap t i) (headAt x+gap t j)=(t.take j).drop i := by
  rw [between,boundary_index c e',boundary_index c e,List.take_append,
    List.take_of_length_le (Nat.le_add_right x.length j),Nat.add_sub_cancel_left,
    ←List.drop_drop,List.drop_left]

theorem invoice_at (m : Canonical (erase S.past)) (e : FirstGap t k) (l : FirstGap t h)
    (o : Ticket p M V) :
    bill T (S.script t) (S.position t k) (S.position t h) o=Almanac.payoff (T:=T) t k h o := by
  have a := boundary_cut m e l
  rw [erase_head] at a
  simp only [bill,script,attach,erase_add,position,point]
  rw [show erase (plain t)=t by simp,a]
  rfl

theorem Granted.hears (typed : Archive.Typed E) (c : Canonical (erase S.past))
    (won : S.Granted J E t key h d₀) (plain : d₀.plan.mode≠Pay.Mode.terminalV) :
    ∃ role i j k o, Speaker E S t key role i j ∧ FirstGap t k ∧ FirstGap t h ∧
      Hearing J E (S.script t) S.start S.first role i j (S.position t k) (S.position t h) o ∧
      d₀=bill T (S.script t) (S.position t k) (S.position t h) o := by
  obtain ⟨r,i,j,a⟩ := receives_key won.signal
  obtain ⟨k,o,e,l,n,rfl⟩ := a.success typed won plain
  exact ⟨_,_,_,k,o,a,e,l,n,(invoice_at c e l o).symm⟩


end Dossier
end
end GSH.Mixed.Cold

