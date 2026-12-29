module

public import GSH.Mixed.OrbitPaid
public import GSH.Mixed.RealChoice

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

variable {l l' r' q' i' j' : Nat}

variable {age : Age p} {letter : RightPacket p M V} {price : M → V}
    {packet item : Pay.Packet (Content p M V)} {entry : Cached p M V}
    {goal : Pay.Goal}

variable {action : HAction p M V} {post : Option Nat}
    {live : 0<count (F.changed v)} {history : Nat → Nat → Option Nat}


structure Operating (J : Dispatching F) (E : Ledger F) : Prop where
  laws : Laws T
  equipped : Equipped J E
  typed : Archive.Typed E
  safe : Reserves J
  size : Storage p s.δ s.g
  weak : E.radius+1≤p.hist
  reserve : p.hist≤p.L.k
  long : E.radius+250≤p.L.R

/-- The actual installed option uses the same forecast and
price even if new raw coordinates put the post in another
congruence class. The optional index is an absolute gap. -/
structure Checkpoint (J : Dispatching F) (E : Ledger F)
    (v : Journal α M (Record D₀ M V b Aux) g.d) (q : Nat)
    (S : RegisterState α M V D₀ b Aux g.d)
    (w : Journal α M (Record D₀ M V b Aux) g.d)
    (x : Incidence.Program α M V D₀ b Aux g.d)
    (post : Option Nat) (action : HAction p M V) : Prop extends Located J E v q S w x where
  body : match post with
    | none => ∃ i j, FreeSeat J E v q S w x i j action
    | some r => x=[] ∧ S.first=q ∧ ∃ age letter price,
        OrbitSeat F S (rest v q) r age letter price ∧
        action=⟨S.start.past,⟨age,true,price⟩⟩

theorem provide (op : Operating J E) (e : Entire J E v)
    (h : readyRight J E v live history q post)
    (last : q≤(visits F v live history).last) (room : p.hist≤q) :
    ∃ S w x action,
      Checkpoint J E v ((visits F v live history).time q) S w x
        (post.map (visits F v live history).time) action := by
  let P := visits F v live history
  have live₀ := path.visits last
  have time : block (F.changed v) (P.time q)=q+1 := path.counts last
  obtain ⟨yes,clear⟩ := h
  cases post with
  | none =>
    obtain ⟨S,w,x,l⟩ := e.locate live₀.1
    have a : p.hist<block (F.changed v) (P.time q) := by omega
    obtain ⟨_,_,action,z⟩ := l.nominate op.safe op.size op.reserve live₀ a (yes _ _ _ l) clear
    exact ⟨_,_,_,action,l,_,_,z⟩
  | some r =>
    obtain ⟨S,w,j,d,age,letter,price,_,l,k,_,_,_,owner,num,_⟩ := yes
    obtain ⟨i,seat,a,b⟩ := (show Phase J E v S w (rest v (P.time q)) from l.phase).assigned e owner
    obtain ⟨n,l₀,rfl⟩ := attend_iff.mp a
    change block (F.changed v) (Turn _ n)+age.val=block (F.changed v) S.first at b
    rw [turn_block l₀,k] at b
    change n+1+age.val=block (F.changed v) (P.time q) at b
    have nr : n=r := by omega
    subst n
    exact ⟨S,w,[],_,l,rfl,k,_,_,_,seat,rfl⟩

end Dossier
end
end GSH.Mixed.Cold

