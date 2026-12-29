module

public import GSH.Mixed.Quad

@[expose] public section

/-!
Extract a winning step by a marked search on one uninterrupted
page. Each raw proposal is tested even if its row will be
defeated. The three rejection searches are based on one more
marked position, before the proposal, between it and the
current arrival, or later in the segment.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

abbrev Remedy (Q V : Type) := Option Q × V

structure Ballot (A Q J V W : Type) where
  fields : Q → List A → List A → J
  idle : Q → List A → List A → V
  offer : Q → W → Remedy Q V → List A → List A → List A → Prop
  before : Q → W → List A → List A → List A → List A → Prop
  inside : Q → W → List A → List A → List A → List A → Prop
  after : Q → W → List A → List A → List A → List A → Prop

namespace Ballot
variable {A Q J V W : Type} (S : Ballot A Q J V W)

def rejected (q : Q) (w : W) (x t y : List A) :=
  (∃ a b, x=a++b ∧ S.before q w a b t y) ∨
  (∃ a b, t=a++b ∧ S.inside q w x a b y) ∨
  (∃ a b, y=a++b ∧ S.after q w x t a b)

def presented (q : Q) (w : W) (e : Remedy Q V) (x y : List A) :=
  ∃ a b, x=a++b ∧ S.offer q w e a b y ∧ ¬S.rejected q w a b y

def present (q : Q) (x y : List A) (e : Remedy Q V) :=
  ∃ w, S.presented q w e x y

def choose (f : Remedy Q V → Prop) (fields : J) (idle : V) : Stroke Q J V :=
  if h : ∃ e, f e then ⟨h.choose.1,fields,h.choose.2⟩ else ⟨none,fields,idle⟩

def round (start : Q) : Round A Q J V where
  start := start
  step q x y := choose (S.present q x y) (S.fields q x y) (S.idle q x y)

structure Regular : Prop where
  fields : ∀ q, Bilateral (S.fields q)
  idle : ∀ q, Bilateral (S.idle q)
  offer : ∀ q w e, Tri (S.offer q w e)
  before : ∀ q w, Quad (S.before q w)
  inside : ∀ q w, Quad (S.inside q w)
  after : ∀ q w, Quad (S.after q w)

variable {S}

theorem Regular.rejected (h : S.Regular) (q : Q) (w : W) :
    Tri (S.rejected q w) :=
  (h.before q w).left.two ((h.inside q w).middle.two (h.after q w).right Or) Or

theorem Regular.presented (h : S.Regular) (q : Q) (w : W) (e : Remedy Q V) :
    Bilateral (S.presented q w e) :=
  ((h.offer q w e).two (h.rejected q w) (fun a b => a ∧ ¬b)).project

theorem Regular.present (h : S.Regular) (hq : Listed Q) (hv : Listed V) (hw : Listed W)
    (q : Q) : Bilateral (S.present q) := by
  apply Bilateral.families (hq.opt.prod hv)
  intro e
  have v : Bilateral (fun x y w => S.presented q w e x y) :=
    Bilateral.families hw (fun w => h.presented q w e)
  exact v.map (fun k => ∃ w, k w)

theorem Regular.steps (h : S.Regular) (hq : Listed Q) (hv : Listed V) (hw : Listed W)
    (start q : Q) : Bilateral ((S.round start).step q) :=
  ((h.present hq hv hw q).two (h.fields q) (fun f g => choose f g)).two
    (h.idle q) (fun k v => k v)

end Ballot
end
end GSH.Mixed.Cold
