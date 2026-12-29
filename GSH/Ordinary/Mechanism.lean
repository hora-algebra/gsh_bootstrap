module

public import GSH.Ordinary.Requests

@[expose] public section

/-!
The actual placement for the family alphabets. The vector address and
the scalar displacement agree at every block, including the blocks of
all inactive modules.
-/

set_option autoImplicit false
namespace GSH.Ordinary
open High Stages Pack
variable {n k : Nat} {τ : Int} {A E : Type}

namespace Scale
variable (a : Scale τ k)

noncomputable def bias : Nat → Nat → Int
| 0,h => a.biasA h
| j+1,_ => a.biasP j

theorem codes (i j h : Nat) {x : Int} (v : Signed (a.w i) x) :
    Enc (a.unit j) (a.w j) (a.bias i h+a.unit i*x) (if j=i then x else 0) := by
  cases i with
  | zero =>
    cases j with
    | zero => exact a.codeA_first h x
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      exact a.codeA_later h j v
  | succ r =>
    by_cases e : j=r+1
    · subst j
      rw [ite_eq_left rfl]
      exact a.codeP_same r x
    · rw [ite_eq_right e]
      exact a.codeP_other r j v e

theorem band (i : Fin (n+1)) (h : Fin n) {x : Int} (v : Signed (a.w i.val) x) :
    (a.frame n).band (family i h) (a.bias i.val h.val + a.unit i.val*x) := by
  revert v
  refine Fin.cases ?_ (fun j => ?_) i
  · intro v
    rw [family_A]
    exact a.bandA _ v
  · intro v
    rw [family_P]
    exact a.bandP _ v

end Scale

structure Clock (A E : Type) (n : Nat) (τ : Int) (k : Nat) where
  tp : 0<τ
  G : Stages.Report (primary n E) (data n A k tp) 12 0 1

theorem clock (n k : Nat) (ha : Listed A) (he : Listed E) (tp : 0<τ) :
    Nonempty (Clock A E n τ k) := by
  obtain ⟨G⟩ := staged (E:=primary n E) (D:=data n A k tp)
    (fun _ => (Listed.fin _).prod he) (data_listed n ha k tp) (δ:=12) (by decide) 0 1
  exact ⟨tp,G⟩

namespace Clock
variable (C : Clock A E n τ k)
abbrev T := Tag C.G.part
abbrev X := Words C.G.part
def scale := fullScale C.G.part k C.tp

theorem width (i : Fin (n+1)) : C.scale.w i.val=(C.G.part i).width :=
  full_width _ _ _ _

noncomputable def O : Order C.G.part where
  N := C.scale.total n
  q := fun i => C.scale.unit i.val
  positive := C.scale.total_pos n
  pos := fun i => C.scale.unit_pos _
  divides := by
    intro i
    rw [←C.width]
    exact Int.dvd_trans (C.scale.onward (by omega)) (C.scale.total_div _)
  prior := by
    intro i j h
    rw [←C.width]
    exact C.scale.prior h

def hint (t : C.T) := (C.G.label t.1 t.2).1.1

noncomputable def bias (t : C.T) := C.scale.bias t.1.val (C.hint t).val

theorem signed {t : C.T} {x : C.X} (g : C.G.L t x) :
    Signed (C.scale.w t.1.val) (val x t.1) := by
  rw [C.width]
  exact val_signed (C.G.lb g) _

theorem valid {t : C.T} {x : C.X} (g : C.G.L t x) :
    C.O.Written x (C.bias t+C.O.q t.1*val x t.1) := by
  intro j
  rw [←C.width]
  have e := C.scale.codes t.1.val j.val (C.hint t).val (C.signed g)
  by_cases n : j=t.1
  · subst j
    rw [ite_eq_left rfl] at e
    exact e
  · rw [ite_eq_right (fun h => n (Fin.ext h))] at e
    rw [val_zero (C.G.foreign g) n]
    exact e

noncomputable def placement : Placement C.G where
  O := C.O
  bias := C.bias
  valid := C.valid

def project (p : Alphabet (primary n E) 0) : Info n E :=
  (family p.1 p.2.1.1,p.2.1.2)

def label (t : C.T) : Alphabet (primary n E) 0 := ⟨t.1,C.G.label t.1 t.2⟩
def info (t : C.T) := project (C.label t)
def cert (t : C.T) : Word A := (C.G.aux t.1 t.2).val
def projectPair (p : Answer (Alphabet (primary n E) 0)) : Pair n E :=
  p.map (fun t => (project t.1,project t.2))
def claim (t : C.T) := projectPair (C.G.claim t)
noncomputable def read (z : Int) := projectPair (C.placement.read z)
noncomputable def cap (i : Nat) := (C.scale.lev (i+1)).L

theorem left {t : C.T} {x : Int} (g : C.placement.L t x) :
    (C.scale.frame n).band (C.info t).1 x := by
  obtain ⟨u,l,rfl⟩ := g
  exact C.scale.band t.1 (C.hint t) (C.signed l)

theorem links (t : C.T) (i : Nat) (h : (C.info t).1.h.val≤i) :
    C.O.top t.1 ∣ C.cap i := by
  have d : t.1.val ≤ (C.info t).1.h.val+1 := family_index t.1 (C.hint t)
  unfold Order.top
  rw [←C.width]
  exact C.scale.onward (show t.1.val≤i+1 by omega)

end Clock
end GSH.Ordinary
