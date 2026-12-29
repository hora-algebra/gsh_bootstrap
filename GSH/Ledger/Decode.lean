module

public import GSH.Ledger.Base

@[expose] public section

/-!
Conversion between words, the two separate stages and
their six-slot numerical forms.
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

def merge (x : a.V) (y : Vec (a.P 1).I) : a.X := fun j =>
  if e : j.1=0 then x (cast (congrArg (fun i => (a.P i).I) e) j.2)
  else y (cast (congrArg (fun i => (a.P i).I) (show j.1=1 by omega)) j.2)

theorem first_merge (x : a.V) (y : Vec (a.P 1).I) :
    block (merge (a:=a) x y) 0=x := by
  funext j;simp [block,merge]

theorem last_merge (x : a.V) (y : Vec (a.P 1).I) :
    block (merge (a:=a) x y) 1=y := by
  funext j;simp [block,merge]

theorem whole (x : a.X) : merge (a:=a) (block x 0) (block x 1)=x := by
  funext j
  obtain ⟨i,u⟩ := j
  have e : i=0 ∨ i=1 := by omega
  rcases e with d|d <;> subst i <;> simp [merge,block]

def parse (f : Form) : L.Piece :=
  ⟨merge (a:=a) (L.fixed.dec f.active) (L.later.dec f.passive),
    L.signals.dec f.supp,f.addr,f.trunc,f.bias⟩

def decode (w : Int) := L.parse (L.sizes.dec w)

def Good (x : L.Piece) := a.safe x.main ∧ L.panels.legal x.aux

theorem goods (f : Form) : L.Good (L.parse f) := by
  refine ⟨fun i => ?_,L.signals.reading _⟩
  have e : i=0 ∨ i=1 := by omega
  rcases e with h|h
  · subst i;simp only [parse,first_merge];exact L.fixed.reading _
  · subst i;simp only [parse,last_merge];exact L.later.reading _

theorem form_parse (h : f.Box L.sizes) : L.form (L.parse f)=f := by
  simp only [form,parse,first_merge,last_merge]
  rw [L.fixed.calculate h.active,L.later.calculate h.passive,L.signals.calculate h.supp]

theorem parse_form (h : L.Good x) : L.parse (L.form x)=x := by
  simp only [parse,form]
  rw [L.fixed.read (h.1 0),L.later.read (h.1 1),L.signals.read h.2,whole]

theorem fdec (w : Int) : L.form (L.decode w)=L.sizes.dec w :=
  L.form_parse (L.sizes.legal w).toBox

theorem decoded (w : Int) : L.Good (L.decode w) := L.goods _
theorem bounds (w : Int) : (L.form (L.decode w)).Legal L.sizes := by
  rw [L.fdec];exact L.sizes.legal _

theorem encode_decode (w : Int) : L.encode (L.decode w)=w%L.sizes.order := by
  rw [encode,L.fdec,L.sizes.recover]

theorem decode_encode (h : L.Good x) (b : (L.form x).Legal L.sizes) :
    L.decode (L.encode x)=x := by
  rw [decode,encode,L.sizes.exact b,L.parse_form h]

theorem decode_mod (w : Int) : L.decode (w%L.sizes.order)=L.decode w := by
  rw [decode,L.sizes.repeat_dec];rfl

end Layout
end
end GSH.Ledger

