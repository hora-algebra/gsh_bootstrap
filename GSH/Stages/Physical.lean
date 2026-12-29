module

public import GSH.Stages.Module
public import GSH.Stages.Select

@[expose] public section

/-!
The physical coordinates of a single stage. A single reserved digit for
each module suffices, since its bin is the same for every earlier reader.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {h : Common E δ k}
    {i : Fin s} {D : Type} {d : Domain s δ}

inductive Head
| common
| address
| reserved

theorem heads : Listed Head :=
  ⟨[.common,.address,.reserved],fun j => by cases j <;> simp⟩

/-- The alphabet and auxiliary fields are now fixed. -/
structure Physical (h : Common E δ k) (i : Fin s) (D : Type) (c : Nat)
    (d : Domain s δ) where
  b : Reader (Full E k i) (Annotation h D c) k d

namespace Physical
variable (a : Physical h i D c d)
abbrev T := a.b.T
abbrev J := Head ⊕ a.b.G.I ⊕ a.b.F
abbrev X := Vec a.J

def top (t : a.T) : Annotation h D c := a.b.data t
def aux (t : a.T) := (a.top t).1
def copy (t : a.T) := (a.top t).2.1
def bin (t : a.T) := (a.top t).2.2.1
def anchor (t : a.T) : Int := (a.top t).2.2.2.1.val
def claim (t : a.T) := (a.top t).2.2.2.2
abbrev lab := a.b.G.lab
abbrev loc := a.b.loc

def initial (t : a.T) : Head → Int
| .common => a.anchor t
| .address => Mix.External.addr δ a.b.n ((a.b.rank t).val+1 : Int)
| .reserved => Mix.External.addr δ (bins s) ((a.bin t).val+1 : Int)

def radix : a.J → Int
| .inl .common => h.cyc.m
| .inl .address => Mix.External.base δ a.b.n
| .inl .reserved => Mix.External.base δ (bins s)
| .inr (.inl j) => a.b.G.base.B j
| .inr (.inr _) => Reader.rad δ

theorem valid (t : a.T) (f : Head) : Digit (a.radix (.inl f)) (a.initial t f) := by
  cases f with
  | common =>
    have := (a.top t).2.2.2.1.isLt
    unfold Digit
    simp only [initial,radix,anchor]
    omega
  | address =>
    have := (a.b.rank t).isLt
    exact Mix.External.base_range (Int.le_of_lt h.pos) (by omega) (by omega)
  | reserved =>
    have := (a.bin t).isLt
    exact Mix.External.base_range (Int.le_of_lt h.pos) (by omega) (by omega)

theorem base_pos (j : a.J) : 0 < a.radix j := by
  have b (n : Nat) : 0 < Mix.External.base δ n := by
    obtain ⟨l,u⟩ := Mix.External.base_range (n:=(n:Int)) (Int.le_of_lt h.pos)
      (Int.le_refl 0) (Int.natCast_nonneg _)
    omega
  match j with
  | .inl .common => exact h.positive
  | .inl .address => exact b a.b.n
  | .inl .reserved => exact b (bins s)
  | .inr (.inl j) => exact a.b.G.base.pos j
  | .inr (.inr _) =>
    have := (Mix.Filters.radix_ok h.pos).dp
    change 0 < 7*Mix.Filters.radixPart δ
    omega

theorem listed : Listed a.J :=
  heads.sumType (a.b.G.idx.sumType a.b.listed)

noncomputable def part : Part where
  T := a.T
  I := a.J
  tags := a.b.G.A.listed
  seq := (Count.thin a.listed.choose).choose
  nd := (Count.thin a.listed.choose).choose_spec.1
  all := fun j => ((Count.thin a.listed.choose).choose_spec.2.2 j).mpr (a.listed.choose_spec j)
  base := ⟨a.radix,a.base_pos⟩
  count := a.b.n
  rank := a.b.rank
  inj := a.b.inj

def pre (z : a.X) : a.b.G.X := fun j => z (.inr (.inl j))
def filt (z : a.X) : a.b.V := fun j => z (.inr (.inr j))

def merge (g : Head → Int) (u : a.b.G.X) (v : a.b.V) : a.X
| .inl f => g f
| .inr (.inl j) => u j
| .inr (.inr j) => v j

def L (t : a.T) (x : a.X) : Prop :=
  (∀ f, x (.inl f)=a.initial t f) ∧ a.b.G.L t (a.pre x) ∧ a.b.L t (a.filt x)

def R (t : a.T) (y : a.X) : Prop :=
  (∀ f, Digit (a.radix (.inl f)) (a.initial t f+y (.inl f))) ∧
  a.b.G.R t (a.pre y) ∧ a.b.R t (a.filt y)

noncomputable def read (l : d.Point) (z : a.X) :=
  a.b.screen l (a.filt z) (a.b.G.read (a.pre z))

def veto (r : d.Id) (l : d.Point) (z : a.X) := a.b.veto r l (a.filt z)

variable {a} {t u : a.T} {x y z : a.X}

theorem left_bound (g : a.L t x) (j : a.J) : Signed (a.radix j) (x j) := by
  match j with
  | .inl f =>
    rw [g.1]
    exact basic_signed (a.valid t f)
  | .inr (.inl j) => exact (a.b.G.digit t j).lb (g.2.1.1 j)
  | .inr (.inr j) => exact (a.b.digit t j).lb (g.2.2 j)

theorem right_bound (g : a.R t y) (j : a.J) : Signed (a.radix j) (y j) := by
  match j with
  | .inl f =>
    have p := a.valid t f
    have q := g.1 f
    unfold Digit Signed at *
    omega
  | .inr (.inl j) => exact (a.b.G.digit t j).rb (g.2.1.1 j)
  | .inr (.inr j) => exact (a.b.digit t j).rb (g.2.2 j)

theorem agree (g : a.L t x) (r : a.R t y) :
    (∀ j, Digit (a.radix j) (x j+y j)) ∧
    omits (a.read (a.loc t) (valSum x y)) (a.lab t) := by
  obtain ⟨u,v,w⟩ := Signals.Layout.agree g.2.1 r.2.1
  constructor
  · rintro (f|(j|j))
    · rw [g.1];exact r.1 f
    · exact u j
    · exact (a.b.digit t j).good (g.2.2 j) (r.2.2 j)
  · change omits (a.b.screen _ _ (a.b.G.read (valSum (a.pre x) (a.pre y)))) _
    rw [v]
    exact Reader.screen_omits _ w

theorem one_view (g : a.L t x) (r : a.R t y) :
    a.read (a.loc t) (valSum x y)=a.b.screen (a.loc t) (a.filt y) (a.b.G.claim t) := by
  obtain ⟨_,v,w⟩ := Signals.Layout.agree g.2.1 r.2.1
  change a.b.screen (a.loc t) (valSum (a.filt x) (a.filt y))
    (a.b.G.read (valSum (a.pre x) (a.pre y)))=_
  rw [v]
  exact Reader.screen_same g.2.2 _ w

theorem active (n : t ≠ u) (g : a.L t x) (r : a.R u y) {l : d.Point}
    (off : d.book.near δ (d.box.coord l) (d.box.coord (a.loc u)))
    (err : ∀ j, Close (a.radix j) δ (x j+y j) (z j)) :
    a.read l z=some (a.lab t,a.lab u) := by
  have ok := Signals.Layout.cross n g.2.1 r.2.1
    (z:=a.pre z) (fun j => err (.inr (.inl j)))
  unfold read
  rw [ok]
  exact Reader.active n g.2.2 r.2.2 off (fun j => err (.inr (.inr j)))

end Physical
end GSH.Stages
