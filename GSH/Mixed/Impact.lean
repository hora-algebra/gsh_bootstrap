module

public import GSH.Mixed.Separation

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
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

namespace Dossier


variable {z' : Incidence.Program α M V D₀ b Aux g.d}

theorem Waiting.revise (fin : F.Final) (hv : Listed V)
    (h : Waiting J E t y S x) (z : Segment L (t++z'))
    (clear : seals t=0) : Waiting J E t z' S x := by
  obtain ⟨_,_,k⟩ := waiting (J:=J) (E:=E) z clear
  obtain ⟨rfl,rfl⟩ := h.same fin hv k
  exact k

theorem Arrived.revise (fin : F.Final) (hv : Listed V)
    (h : Arrived J E S t) (z : Segment L (erase S.past++y)) :
    Arrived J E S y := (Waiting.revise fin hv (.blank h) z h.clear).arrived

theorem Arrived.instant (cover : Covered J E A)
    (h : Arrived J E S (x++y)) (quiet : S.Quiet J E (x++y) x.length)
    (ne : x≠[]) :
    let G := (J.press E A phi).agenda
    (G.queries L).instant (erase S.past++x) y=
      some (G.round.step (S.written A) x y).charge := by
  have e := (quiet.judged cover h.one (h.opens (phi:=phi) cover) ne).1
  have ok := h.segment
  unfold Hot.Agenda.queries Round.query
  dsimp only
  rw [List.append_assoc,ite_eq_left ok,e]
  rfl

theorem Arrived.silent (cover : Covered J E A)
    (h : Arrived J E S (x++y)) (quiet : S.Quiet J E (x++y) (x.length+1))
    (ny : y≠[]) : Cold.Quiet ((J.press E A phi).agenda.queries L) T (erase S.past) x := by
  intro l r k ne
  subst x
  rw [List.append_assoc] at h quiet
  have u := quiet.down (i:=l.length+1) (by rw [List.length_append];omega)
  refine ⟨r++y,?_⟩
  rw [h.instant cover (u.down (Nat.le_succ _)) ne,u.empty cover h.one]
  rw [ite_eq_right (show r++y≠[] from fun e => ny (List.append_eq_nil_iff.mp e).2)]

theorem Arrived.sum (cover : Covered J E A)
    (h : Arrived J E S (x++y)) (quiet : S.Quiet J E (x++y) x.length)
    (ne : x≠[]) :
    let G := (J.press E A phi).agenda
    Pulse (G.queries L) T (erase S.past) x (G.round.step (S.written A) x y).charge := by
  have a := h.instant (phi:=phi) cover quiet ne
  induction x using Round.snoc with
  | nil => contradiction
  | append_singleton l c _ =>
    rw [List.append_assoc] at h
    rw [List.append_assoc,List.length_append] at quiet
    exact .inr ⟨_,_,_,rfl,h.silent cover quiet (by simp),a⟩

theorem Arrived.payment (cover : Covered J E A)
    (h : Arrived J E S (x++y)) (hit : S.Due J E (x++y) i x.length d₀) :
    Pulse ((J.press E A phi).agenda.queries L) T (erase S.past) x d₀.amount := by
  have q := h.sum (phi:=phi) cover hit.2 (List.ne_nil_of_length_pos hit.1.positive.1)
  dsimp only at q
  rw [hit.1.triggered cover h.one] at q
  exact q

theorem Arrived.closed (cover : Covered J E A)
    (h : Arrived J E S t) (endpay : S.Quiet J E t (t.length+1)) :
    Pulse ((J.press E A phi).agenda.queries L) T (erase S.past) t (J.balance S.past t) := by
  by_cases e : t=[]
  · subst t
    exact .inl ⟨rfl,by simp [Dispatching.balance,show ¬Through ([] : Incidence.Program α M V D₀ b Aux g.d) from fun e => by cases e.count]⟩
  have full : Arrived J E S (t++[]) := by simpa
  have k : S.Quiet J E (t++[]) (t.length+1) := by simpa
  have a := full.sum (phi:=phi) cover (k.down (Nat.le_succ _)) e
  dsimp only at a
  rw [k.empty cover full.one] at a
  simpa only [List.append_nil,ite_true] using a


end Dossier
end
end GSH.Mixed.Cold

