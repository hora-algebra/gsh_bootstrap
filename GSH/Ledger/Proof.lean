module

public import GSH.Ledger.Allowed

@[expose] public section

/-!
The ordinary report, the exact upper and lower extrema
and the validity of the compressed prefix are simultaneously
verified on any equal-tag contact.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

theorem profile_eq {I : Type} (b : LowPulse.Block I) (x : Vec I) (h : b.ok x) :
    profile b.size (b.enc x)=b.edges x := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simpa only [profile,LowPulse.Block.edges,decide_eq_true_eq] using b.edge h t

theorem record_eq (l : L.Left t x) (h : L.RawR t y) :
    (L.form (L.add x y)).record L.sizes=L.record t y := by
  obtain ⟨u,v,m,n⟩ := r.valid p l.tuple h.tuple
  have active : profile L.fixed.size (L.fixed.enc (block (valSum x.main y.main) 0))=
      (r.profile t).1 0 := (profile_eq _ _ (u 0)).trans (congrFun m 0)
  have late : profile L.later.size (L.later.enc (block (valSum x.main y.main) 1))=
      (r.profile t).1 1 := (profile_eq _ _ (u 1)).trans (congrFun m 1)
  have signal : profile L.signals.size (L.signals.enc (valSum x.aux y.aux))=
      (r.profile t).2.1 := (profile_eq _ _ v).trans n
  change Summary.mk (x.addr+y.addr)
    (profile L.fixed.size (L.fixed.enc (block (valSum x.main y.main) 0)))
    (profile L.signals.size (L.signals.enc (valSum x.aux y.aux)))
    (x.trunc+y.trunc)
    (profile L.later.size (L.later.enc (block (valSum x.main y.main) 1)))
    (x.bias+y.bias)=_
  rw [active,late,signal,l.addr,l.trunc,l.bias]
  rfl

theorem accept (l : L.Left t x) (h : L.RawR t y) :
    L.Right t y ↔ (L.form (L.add x y)).Legal L.sizes := by
  rw [(L.box l h).2.legal,L.record_eq l h,Right]
  exact and_iff_right h

theorem agreement (l : L.Left t x) (h : L.Right t y) :
    (L.form (L.add x y)).Legal L.sizes := (L.accept l h.1).mp h

theorem pair (l : L.Left t x) (h : L.Right t y) :
    Digit L.sizes.order (L.encode x+L.encode y) ∧
    L.decode (L.encode x+L.encode y)=L.add x y := by
  rw [←L.total]
  have legal := L.agreement l h
  exact ⟨legal.value,L.decode_encode (L.box l h.1).1 legal⟩

def read (w : Int) := a.R.read (L.decode w).main

theorem agree (l : L.Left t x) (h : L.Right t y) :
    L.read (L.encode x+L.encode y)=a.R.claim t := by
  rw [read,(L.pair l h).2]
  exact (a.R.agree l.tuple.1.1 h.1.tuple.1.1).2.1

theorem endpoints (l : L.Left t x) (h : L.Right t y) :
    (L.encode x+L.encode y=0 ↔ (L.record t y).first) ∧
    (L.encode x+L.encode y=L.sizes.order-1 ↔ (L.record t y).last L.sizes) := by
  rw [←L.total,←L.record_eq l h.1]
  exact ⟨(L.agreement l h).first,(L.agreement l h).last⟩

end Layout
end
end GSH.Ledger

