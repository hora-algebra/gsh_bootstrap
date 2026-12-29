module

public import GSH.PortFront.Install
public import GSH.EqualEnd.Birth

@[expose] public section

/-! A discharged hard single U is a fresh low opening at an
empty prior history. Its new script has no West witnesses. -/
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
open GSH.Fixture GSH.Fixture.Cove

local notation "Z₀" => FirstSite.empty A M V D b Aux g.d
local notation "a₀" => Cove.restart T L f
local notation "s₀" => play T L f v

theorem blank (E : Ledger F) (l : Nat) (yes : ActiveFrame L t [] f v)
    (ok : Segment L t) :
    let a := name [] f
    Standing E l ((Z₀).script t) (Z₀).first a.output (Z₀).start.past a.saved.left a.left := by
  intro a
  have here : erase ((Z₀).script t)=t := returns _
  have absent {i k : Nat} (g : F.Prior k ((Z₀).script t) a.output i) : False := by
    have on : Alive (F.line t) i := by
      have u : Alive (F.line (erase ((Z₀).script t))) i := g.2.1.alive
      rwa [here] at u
    apply FirstSite.no_site F ok.1 yes _ on
    have lt : i<0+f.writing.length := g.1
    omega
  constructor
  · rw [Almanac.permitted,here];exact ok.1
  · rintro _ ⟨_,_,(⟨_,ff,_⟩|⟨_,_,ff⟩),_,_⟩ <;> cases ff
  · intro z k lt
    rw [here] at k
    have e := k.apart (known yes.active yes.valid yes.text) lt
    have h : z.output≤0 := e
    have := k.long
    have := F.length_pos
    omega
  · exact fun _ g => (absent g).elim
  exact fun _ _ g => (absent g).elim

theorem afresh (J : Dispatching F) (E : Ledger F) (l : Nat)
    (test : ((J.press E cap phi).agenda.queries L).Tests)
    (cover : Covered J E cap) (laws : Laws T)
    (read : ((J.press E cap phi).agenda.queries L).Reader)
    (ok : f.Admissible L) (wf : WellFormed L v)
    (own : (a₀).Own c L s₀) :
    ∃ i, Opened J E a₀ c l s₀
      (read.pass T (read.C.act ((template f).script T L),T.zero) (cutSeal v).1).2
      Z₀ [] s₀ i := by
  have wait := FirstSite.new_waiting (J:=J) (B:=E) wf ok
  have edge : headAt ((template f).script T L)=(a₀).output :=
    width_advance [] (Cove.renew T L f)
  have issue := wait.issued own (Nat.le_trans ((new_known (v:=v) ok).halt F.space).2 (Nat.le_of_eq edge.symm))
    (Nat.le_of_eq edge)
  have word : erase ((Z₀).script s₀)=s₀ := returns _
  have cost := new_debit (v:=v) F J.S J.reg J.step laws.onto ok
  have money := wait.value_at read test cover laws ((template f).legal T L (proper ok)).1.2 T.zero
  have bill := blank E l (new_frame (T:=T) ok) (new_valid ok wf)
  refine ⟨_,issue,word,⟨Nat.zero_le _,?_⟩,?_,rfl,_,bill.pre,bill.checks,?_⟩
  · change F.debit J.S J.reg J.step (erase ((Z₀).script s₀)) (a₀).output=T.act T.zero _
    rw [word,cost,laws.onto.transport]
  · rw [money,show (a₀).saved.left.claim=T.zero from rfl]
    simp only [resume,laws.onto.transport]
    rfl
  rw [Int.sub_zero]
  exact wants ..

end PortFront
end
end GSH.Mixed.Cold

