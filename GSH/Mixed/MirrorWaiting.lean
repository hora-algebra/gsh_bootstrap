module

public import GSH.Mixed.MirrorChain

@[expose] public section

/-! Spellings can differ at the retained cursor even though
every earlier charge and effective register coincide. -/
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


variable {x' y' : Incidence.Program α M V D₀ b Aux g.d}

theorem Mirror.complete (z : Mirror J E S (x++y) S₁ (x'++y') q)
    (laws : Laws T) (g : SameRead J E (erase S.past) (erase S₁.past))
    (a₀ : Waiting J E t y S x) (a₁ : Waiting J E t' y' S₁ x')
    (cut : Canonical t) (cut' : Canonical t') (eq : headAt t=headAt t') (last : headAt t=q)
    (ne : y≠[]) (ne' : y'≠[]) :
    SameRead J E t t' := by
  have e₀ : Canonical x := z.source.canonical.add.mp (a₀.place.symm ▸ cut)
  have e₁ : Canonical x' := z.target.canonical.add.mp (a₁.place.symm ▸ cut')
  have base : headAt (erase S.past)=headAt (erase S₁.past) := by
    rw [erase_head,erase_head];exact z.base
  have pair : PrefixPair R.letter q (erase S.past) x y (erase S₁.past) x' y' := by
    refine ⟨z.source.canonical,z.target.canonical,e₀,e₁,base,?_,by rw [a₀.place,last];exact Nat.le_refl _,?_⟩
    · rw [←a₀.place,←a₁.place,head_advance,head_advance] at eq
      omega
    rw [List.append_assoc,List.append_assoc]
    simpa only [script,attach,erase_add,returns] using z.same.same
  intro cap Y field read cover test
  rw [←a₀.place,←a₁.place]
  exact pair.replay test laws (g read cover test)
    (a₀.arrived.silent cover a₀.quiet ne).account (a₁.arrived.silent cover a₁.quiet ne').account

theorem Waiting.smooth (h : Waiting J E t y S x)
    (op : Operative J E) (seg : Segment L (t'++y'))
    (cut : Canonical t) (cut' : Canonical t')
    (same : Smooth R.letter (t++y) (t'++y') (headAt t)) (eq : headAt t=headAt t')
    (live : Alive (F.line (t++y)) (headAt t)) (later : headAt t'<F.stop (t'++y')) :
    ∃ S₁ x', Waiting J E t' y' S₁ x' ∧ Mirror J E S (x++y) S₁ (x'++y') (headAt t) ∧
      (y≠[] → y'≠[] → SameRead J E t t') := by
  have first : S.first≤headAt t := by
    rw [←h.place,head_advance,erase_head];exact Nat.le_add_right _ _
  have text : erase S.past++(x++y)=t++y := by rw [←List.append_assoc,h.place]
  obtain ⟨S₁,u,f',z,g⟩ := h.arrived.replayed op seg
    (by rw [text];exact same) (by rw [text];exact live) (by rwa [eq]) first
  have new : headAt (erase S₁.past)≤headAt t' := by
    rw [erase_head,←eq];exact Nat.le_trans (Nat.le_of_eq z.base.symm) first
  obtain ⟨x',new',rfl⟩ := z.target.canonical.before new f'.symm
  have l : FirstGap (x++y) x.length := (FirstGap.split ..).mpr
    (z.source.canonical.add.mp (by rw [h.place];exact cut))
  have r : FirstGap (x'++y') x'.length := (FirstGap.split ..).mpr
    (z.target.canonical.add.mp (by rw [←new'];exact cut'))
  have e : S.position (x++y) x.length=headAt t := by
    rw [position,Journal.cut,←h.place,head_advance,erase_head]
  have e' : S₁.position (x'++y') x'.length=headAt t' := by
    rw [position,Journal.cut, new',head_advance,erase_head]
  have quiet := z.silence op l r (e.trans (eq.trans e'.symm)) (Nat.le_of_eq e) h.quiet
  have a : Waiting J E t' y' S₁ x' := ⟨new'.symm,z.target,quiet⟩
  exact ⟨_,_,a,z,z.complete op.law g h a cut cut' eq rfl⟩


end Dossier
end
end GSH.Mixed.Cold

