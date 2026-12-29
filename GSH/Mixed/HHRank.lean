module

public import GSH.Mixed.HHReverse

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

variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}
    {z₁ z₂ : V} {Θ : Nat} {k' a₀ c₀ : Nat}


private theorem at_live {P : Line} (h : Alive P i) : P.pick i=i := by
  have lo : min i P.bound≤P.pick i := (search _ _ _).lower
  have hi : P.pick i≤i := (search _ _ _).least i (Nat.le_refl _) h.1 h.2
  have := h.1
  omega

theorem _root_.GSH.Boundary.Suffix.rank_forward
    (h : GSH.Boundary.Suffix F t t' j j')
    (e : i+j'=i'+j) (d : k+j'=k'+j) (late : j+s.δ+200*s.R≤i)
    (live : Alive (F.line t) i) (other : Alive (F.line t') i')
    {a : Rank p} (claim : lineRank p (F.line t) s.δ i k=some a) :
    lineRank p (F.line t') s.δ i' k'=some a := by
  obtain ⟨vis,ord⟩ := lineRank_eq.mp claim
  have := vis.after
  have r : ReadAt (F.actual t h.ha) j (i-j) (k-j) := by
    rw [ReadAt,show j+(i-j)=i by omega,show j+(k-j)=k by omega]
    change (F.line t).Visible s.δ ((F.line t).pick i) k
    rwa [at_live live]
  have right := h.right (n:=i-j) (by omega)
  have sees := read_on_right (A:=F.actual t h.ha) (B:=F.actual t' h.hb) right h.shield.left h.shield.right r
  have eq := rank_on_right (A:=F.actual t h.ha) (B:=F.actual t' h.hb) right h.shield.left h.shield.right r
  rw [ReadAt,show j'+(i-j)=i' by omega,show j'+(k-j)=k' by omega] at sees
  rw [RankAt,RankAt,show j'+(i-j)=i' by omega,show j'+(k-j)=k' by omega,
    show j+(i-j)=i by omega,show j+(k-j)=k by omega] at eq
  change (F.line t').Visible s.δ ((F.line t').pick i') k' at sees
  change (F.line t).slot s.δ ((F.line t).pick i) k=
    (F.line t').slot s.δ ((F.line t').pick i') k' at eq
  rw [at_live live,at_live other] at eq
  rw [at_live other] at sees
  exact lineRank_eq.mpr ⟨sees,eq.symm.trans ord⟩

theorem StableHigh.rank (h : StableHigh J E t t' i i' j j')
    (g₀ : GSH.Boundary.Suffix F t t' j j') (d : k+j'=k'+j)
    (late : F.okHigh J.S J.B t i → j+s.δ+200*s.R≤F.firstAt J.S J.B t i) :
    F.hRank J.S J.B t i k=F.hRank J.S J.B t' i' k' := by
  unfold Almanac.hRank requestedRank
  rw [h.high.both]
  split
  · next new =>
    have old := h.high.both.mpr new
    have l := F.le_visit _ _ old
    have r := F.le_visit _ _ new
    have a : Alive (F.line t) (F.firstAt J.S J.B t i) := ⟨l,(search _ _ _).yes l⟩
    have c : Alive (F.line t') (F.firstAt J.S J.B t' i') := ⟨r,(search _ _ _).yes r⟩
    have := h.high.first
    have := late old
    exact option_eq (fun _ => ⟨g₀.rank_forward h.high.first d this a c,
      g₀.symm.rank_forward h.high.first.symm d.symm (by omega) c a⟩)
  rfl
end
end GSH.Mixed.Cold
