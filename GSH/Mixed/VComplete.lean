module

public import GSH.Mixed.VRevised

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

namespace Dossier

variable {a c z : PortRef α M V D₀ b Aux g.d}
    {o : Ticket p M V} {d₁ : Bid p M V}

variable {l left right t₀ x₀ y₀ u₀ : Incidence.Program α M V D₀ b Aux g.d}
    {name : VName p} {π : LowPlan p M V}
    {z₀' z₁ z₂ : V} {age : Age p} {letter : RightPacket p M V}
    {price : M → V} {slot₀ slot₁ i₀ j₀ q₀ q₁ k₀ h : Nat}
    {post : Option Nat} {action : HAction p M V}
    {read : ((J.press E A phi).agenda.queries L).Reader}

variable {v' w' : Journal α M (Record D₀ M V b Aux) g.d}
    {cap j' l' m' r' q' a₀ l₀ : Nat}
variable {slot : Nat} {explicit : Explicit p M V} {Δ : Int} {goal : Pay.Goal}
    {recent : Recent p} {m₀ m₁ : Message p} {«recall» : PacketSpec.Recall p M V}
    {row : Row p} {src : Beacon.Past p} {f : Residual p M V}
    {packet : Pay.Packet (Content p M V)}
    {key key' dest key₀ N : Nat}

variable {e : Nat}

variable {place : Position p} {r₁ : Nat}

/-- A single small-V receipt can cover every sufficiently
long successful donor. In particular the ordinal can retain an
earlier low claim without requiring the receiver to know the
history preceding the common origin. -/
theorem VSlot.service
    (old : VSlot J E v q S w x (headAt l+Tape.prospect s k t₀))
    (setup : VSetup J E read m) (text : erase v=l++t₀)
    (active : (F.line (l++t₀)).chart.step (headAt l+Tape.prospect s k t₀) p.L.d<F.stop (l++t₀)) :
    Service J E read l t₀ k q m := by
  by_cases busy : Busy J E S (x++rest v q) x.length
  · obtain ⟨_,_,_,_,_,_,name,row,f,addr,prepared⟩ := old.prepare setup text active busy
    intro z
    exact ⟨via name row f,name,_,prepared.uniform setup text old addr⟩
  exact old.free setup text busy

theorem VSetup.hasV (setup : VSetup J E read m) : HasV J E read m := by
  intro v l t k q S w x text _ _ active old
  exact old.service setup text active

theorem hasV (op : Operating J E) (fin : F.Final) (hv : Listed V)
    (test : ((J.press E A phi).agenda.queries L).Tests) (cover : Covered J E A)
    (ranks : Ranks p s.δ s.g)
    (enough : 100*(m+3)+3000<p.L.d)
    (cost : 100*(vWindow E+1)≤p.L.d) :
    HasV J E read m :=
  VSetup.hasV ⟨op,fin,hv,test,cover,ranks,enough,cost⟩


end Dossier
end
end GSH.Mixed.Cold

