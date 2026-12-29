module

public import GSH.PortBasis.Send
public import GSH.Cove.Close
public import GSH.Mixed.Geom.Front

@[expose] public section

/-! A finite initial piece common to every active spelling of
a candidate run. Its end precedes any outstanding disclosure. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortFront
open PortLift Dossier PortProbe Bulletin PortPack
variable {cap : AuditCap A M (Record D M V b Aux) g.d}
    {Y : Type} {ω : Incidence.Opening D V}
    {phi : AnswerKey p M V cap → Incidence.Program A M V D b Aux g.d →
      Incidence.Program A M V D b Aux g.d → Y}
    {get : Y → Header p M V (Survey D V)}
    {read : ((J.press E cap phi).agenda.queries L).Reader}

variable {G : Geom.Run A} {active : Geom.Control R} {z : Word A}
    {v₀ v₁ : V} {prior : Geom.Prior}
    {f : Geom.Frame A M (Record D M V b Aux) g.d}
    {state : read.Display}
open GSH.Fixture

def take (s : GSH.Sites.Scale) (M V Aux : Type) (D : Beacon.Ports U n) (b : Nat)
    (R : Raw A g) (G : Geom.Run A) (prior : Geom.Prior) :=
  let t := G.front R prior M (Record D M V b Aux)
  t.take (index t (100*s.δ-G.entry R prior*G.q))

structure First (s : GSH.Sites.Scale)
    (f : Geom.Frame A M (Record D M V b Aux) g.d)
    (x : Incidence.Program A M V D b Aux g.d) : Prop where
  literal : ∃ w, f.emit=x++w
  length : headAt x+f.startTrim=100*s.δ
  clean : seals x=0
  aligned : ∀ u, Canonical (u++x)

theorem visible (G : Geom.Run A) (R : Raw A g) (p : Geom.Prior) :
    seals (G.front R p M (Record D M V b Aux))=0 := by
  rw [Geom.Run.front,seals_append,seals_plain]
  rfl

theorem front (ready : G.Ready active z prior)
    (on : active.kind (G.count R)≠.passive)
    (wide : Wide s g.d L) (size : L≤80*g.base)
    (T : Action A M V) (a₀ : Record D M V b Aux) :
    First s (G.frame active z prior T a₀) (take s M V Aux D b R G prior) := by
  let t := G.front R prior M (Record D M V b Aux)
  let i := 100*s.δ-G.entry R prior*G.q
  have span : G.entry R prior*G.q≤3*g.d := ready.good.input
  have length := wide.long
  have shape := wide.facts
  have le : i≤headAt t := by
    rw [Geom.Run.front_length]
    have := Nat.le_mul_of_pos_right (80*g.base) ready.run.positive
    unfold i
    omega
  have eq : headAt (t.take (index t i))=i := head_index_of_le le
  have pos : 0<i := by unfold i;omega
  change First _ _ (t.take (index t i))
  constructor
  · obtain ⟨w,e⟩ := ready.opens on T a₀
    refine ⟨t.drop (index t i)++w,?_⟩
    rw [←List.append_assoc,List.take_append_drop]
    exact e
  · rw [eq,(ready.frame_trims).1]
    unfold i;omega
  · have root : seals t=0 := visible G R prior
    have h := congrArg seals (List.take_append_drop (index t i) t)
    rw [seals_append,root] at h
    omega
  intro u
  rcases gap.taken le with e | ⟨v,a,e⟩
  · rw [e] at eq
    exact (Nat.ne_of_lt pos eq).elim
  exact .inr ⟨u++v,a,by rw [e,List.append_assoc]⟩

theorem shared {G' : Geom.Run A} (lo : G.lo=G'.lo) (phase : G.f=G'.f)
    (period : G.q=G'.q) (R : Raw A g) (prior : Geom.Prior) :
    take s M V Aux D b R G prior=take s M V Aux D b R G' prior := by
  simp only [take,Geom.Run.change_front lo phase period,Geom.Run.entry,Geom.Run.start,
    phase,period,lo]


end PortFront
end
end GSH.Mixed.Cold

