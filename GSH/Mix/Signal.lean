module

public import GSH.Mix.Fine
public import GSH.Mix.Sectors
public import GSH.Mix.Tally

@[expose] public section

/-!
The two extra layers, the fine signal and the four forbidden-label tests.
The records for passive arms use only scalar residues. Active records use
only their group and a prediction list. No information about the other arm
is used to prepare a projection. See §§7.4–7.5.
-/

set_option autoImplicit false
namespace GSH.Mix.Fine
open GSH.Mix.Carry

abbrev Word := Nat → Int

variable {c : Clock} {m : Nat} {L G : Type}
  {x y z : Word} {C r s d α β : Int}

structure Layer (c : Clock) (m : Nat) (L : Type) where
  cols : List Nat
  nonempty : 0 < cols.length
  inside : ∀ i, i ∈ cols → i < m
  mark : L → Int

namespace Layer
variable (a : Layer c m L)

def indicated (x : Word) (l : L) (r : Int) : Prop :=
  2*a.cols.length ≤ 9*hits a.cols (fun i => Close (c.b i) (x i) (a.mark l) r)

def separated (sel : L → Prop) (r : Int) : Prop :=
  ∀ i, i ∈ a.cols → ∀ u v, sel u → sel v → u ≠ v →
    ¬Close (c.b i) (a.mark u) (a.mark v) (r+r)

theorem few {sel : L → Prop} (ok : a.separated sel r) (x : Word) :
    Small (fun l => sel l ∧ a.indicated x l r) 4 := by
  let edge (l : L) (i : Nat) := sel l ∧ Close (c.b i) (x i) (a.mark l) r
  apply Small.density (d := 1) (k := 2) (s := 9) a.cols a.nonempty edge
  · intro i hi
    apply Small.unique
    intro u v hu hv
    by_cases eq : u=v
    · exact eq
    · exact False.elim (ok i hi u v hu.1 hv.1 eq (hu.2.symm.trans hv.2))
  · rintro l ⟨selected,cert⟩
    apply Nat.le_trans cert
    apply Nat.mul_le_mul_left
    exact hits_mono (fun _ _ h => ⟨selected,h⟩)
  · decide

theorem move {l : L} (marked : a.indicated x l r)
    (drift : ∀ i, i ∈ a.cols → Close (c.b i) (y i) (x i) d)
    (budget : d+r ≤ s) : a.indicated y l s := by
  apply Nat.le_trans marked
  apply Nat.mul_le_mul_left
  apply hits_mono
  intro i hi hx
  exact ((drift i hi).trans hx).mono budget

/-- Witnesses to the ordered (0,1) bits in this layer. -/
def ordered (x y : Word) (l : L) : Prop :=
  2*a.cols.length ≤ 9*hits a.cols (fun i => x i + y i = a.mark l)

theorem fire {l : L} (w : a.ordered x y l)
    (err : ∀ i, i < m → Close (c.b i) (z i) (x i + y i) d)
    (budget : d ≤ s) : a.indicated z l s := by
  apply Nat.le_trans w
  apply Nat.mul_le_mul_left
  apply hits_mono
  intro i hi hx
  have h := err i (a.inside i hi)
  rw [hx] at h
  exact h.mono budget
end Layer

structure Rules (c : Clock) (m : Nat) (C : Int) (L G : Type) where
  owner : L → G
  first : G → Layer c m L
  second : G → Layer c m L
  sep1 : ∀ g, (first g).separated (fun l => owner l=g) (2*C+10)
  sep2 : ∀ g, (second g).separated (fun l => owner l=g) (2*C+10)
  plain : c.lost m = 0
  pos : 10 ≤ C

inductive Part (L G : Type) where
  | active (g : G) (tab : L → Prop)
  | passive (residue : Int)

def Part.owns (a : Part L G) (g : G) : Prop :=
  match a with
  | .active h _ => g=h
  | .passive _ => False

/-- A right projection outside the two whole-group exclusions. -/
def Part.valid (a : Part L G) (owner : L → G) : Prop :=
  match a with
  | .active h tab => ∀ g, g ≠ h → Small (fun l => owner l=g ∧ tab l) 4
  | .passive _ => True

def Part.represents (c : Clock) (m : Nat) (a : Part L G) (α : Int) (x : Word) : Prop :=
  match a with
  | .active _ _ => Signed c x m ∧ Close (c.w m) (val c x m) α 0
  | .passive t => t % c.w m = α % c.w m ∧ x=GSH.Mix.Sectors.digits c m t

theorem Part.raw {a : Part L G} (ok : a.represents c m α x) :
    Signed c x m ∧ Close (c.w m) (val c x m) α 0 := by
  cases a with
  | active _ _ => exact ok
  | passive t =>
    have h : t%c.w m=α%c.w m ∧ x=GSH.Mix.Sectors.digits c m t := ok
    rw [h.2]
    obtain ⟨digits,total⟩ := GSH.Mix.Sectors.equation c m t
    refine ⟨canonical_signed digits,?_⟩
    change Close (c.w m) (GSH.Mix.Sectors.read c m m t) α 0
    rw [total,h.1]
    exact (Close.rep α _).symm

namespace Rules
variable (v : Rules c m C L G) {a b : Part L G} {l : L}

def lights (z : Word) (l : L) : Prop :=
  (v.first (v.owner l)).indicated z l (C+4) ∧
  (v.second (v.owner l)).indicated z l (C+4)

/-- The fine signal is read only if both layers certify the unique
self-pair in the fine report. -/
def signal (report : Option (L × L)) (z : Word) (l : L) : Prop :=
  report = some (l,l) ∧ v.lights z l

theorem signal_unique {report : Option (L × L)} {u : L}
    (h : v.signal report z l) (j : v.signal report z u) : l=u := by
  simpa using h.1.symm.trans j.1

theorem same_label {report : Option (L × L)} (pair : report = some (l,l))
    (left : Signed c x m) (right : Signed c y m) (target : Canonical c z m)
    (cl : Close (c.w m) (val c z m) (val c x m + val c y m) C)
    (ordered1 : (v.first (v.owner l)).ordered x y l)
    (ordered2 : (v.second (v.owner l)).ordered x y l) :
    v.signal report z l := by
  have p := v.pos
  have err : ∀ i, i < m → Close (c.b i) (z i) (x i + y i) C :=
    fun _ hi => raw_sum left right target v.plain (by omega) cl hi
  exact ⟨pair,(v.first _).fire ordered1 err (by omega),
           (v.second _).fire ordered2 err (by omega)⟩


def leftProof (a : Part L G) (x : Word) : Prop :=
  match a with
  | .active g _ => ∀ h, h ≠ g → ∀ i, i ∈ (v.first h).cols → x i = 0
  | .passive _ => True

def rightProof (a : Part L G) (y : Word) : Prop :=
  match a with
  | .active g tab =>
    (∀ h, h ≠ g → ∀ i, i ∈ (v.second h).cols → y i = 0) ∧
    (∀ l, v.owner l ≠ g → (v.first (v.owner l)).indicated y l (2*C+10) → tab l)
  | .passive _ => True

/-- These predicates are computed from coarse projections alone. -/
def localBan (a b : Part L G) (l : L) : Prop :=
  match a,b with
  | .active _ _, .active _ tab => tab l
  | .active _ _, .passive t =>
     (v.first (v.owner l)).indicated (GSH.Mix.Sectors.digits c m t) l (2*C+10)
  | .passive t, .active _ _ =>
     (v.second (v.owner l)).indicated (GSH.Mix.Sectors.digits c m t) l (2*C+10)
  | .passive t, .passive u =>
     (v.first (v.owner l)).indicated (GSH.Mix.Sectors.digits c m (t+u)) l (2*C+10)

def deny (a b : Part L G) (l : L) : Prop :=
  a.owns (v.owner l) ∨ b.owns (v.owner l) ∨ v.localBan a b l

/-- Every surviving signal in a physical cross-pair is detected in its
forbidden set, with no access to the other arm's signed decomposition. -/
theorem detected (left : a.represents c m α x) (right : b.represents c m β y)
    (allowedL : v.leftProof a x) (allowedR : v.rightProof b y)
    (target : Canonical c z m) (cl : Close (c.w m) (val c z m) (α+β) C)
    (lit : v.lights z l) : v.deny a b l := by
  have pos := v.pos
  have lraw := Part.raw left
  have rraw := Part.raw right
  have total : Close (c.w m) (val c z m) (val c x m + val c y m) C := by
    simpa using cl.trans (lraw.2.add rraw.2).symm
  have pair : ∀ i, i < m → Close (c.b i) (z i) (x i+y i) C :=
    fun _ hi => raw_sum lraw.1 rraw.1 target v.plain (by omega) total hi
  have ifFirst : (∀ i, i ∈ (v.first (v.owner l)).cols → x i = 0) →
      (v.first (v.owner l)).indicated y l (2*C+10) := by
    intro hx
    apply (v.first (v.owner l)).move (d := C) lit.1 _ (by omega)
    intro i hi
    have atDigit := (pair i ((v.first _).inside i hi)).symm
    rwa [hx i hi,Int.zero_add] at atDigit
  have ifSecond : (∀ i, i ∈ (v.second (v.owner l)).cols → y i = 0) →
      (v.second (v.owner l)).indicated x l (2*C+10) := by
    intro hx
    apply (v.second (v.owner l)).move (d := C) lit.2 _ (by omega)
    intro i hi
    have atDigit := (pair i ((v.second _).inside i hi)).symm
    rwa [hx i hi,Int.add_zero] at atDigit
  by_cases one : a.owns (v.owner l)
  · exact Or.inl one
  by_cases two : b.owns (v.owner l)
  · exact Or.inr (Or.inl two)
  apply Or.inr
  apply Or.inr
  cases a with
  | active g tab =>
    simp only [leftProof] at allowedL
    have hit := ifFirst (allowedL _ one)
    cases b with
    | active h table =>
      simp only [rightProof] at allowedR
      exact allowedR.2 l two hit
    | passive t =>
      simp only [Part.represents] at right
      rw [right.2] at hit
      exact hit
  | passive t =>
    simp only [Part.represents] at left
    cases b with
    | active h table =>
      simp only [rightProof] at allowedR
      have hit := ifSecond (allowedR.1 _ two)
      rw [left.2] at hit
      exact hit
    | passive u =>
      simp only [Part.represents] at right
      obtain ⟨digs,eq⟩ := GSH.Mix.Sectors.equation c m (t+u)
      have known : Close (c.w m) (val c z m)
          (val c (GSH.Mix.Sectors.digits c m (t+u)) m) C := by
        change val c (GSH.Mix.Sectors.digits c m (t+u)) m = _ at eq
        rw [eq]
        have h := (Close.of_eq_mod left.1).add (Close.of_eq_mod right.1)
        simpa using (cl.trans h.symm).repR
      apply (v.first (v.owner l)).move (d := C) lit.1 _ (by omega)
      intro i hi
      exact (plain_digit digs target v.plain (by omega) known
             ((v.first (v.owner l)).inside i hi)).symm


theorem firstBound (g : G) (y : Word) :
    Small (fun l => v.owner l = g ∧
      (v.first (v.owner l)).indicated y l (2*C+10)) 4 := by
  apply ((v.first g).few (v.sep1 g) y).implies
  rintro l ⟨eq,cert⟩
  rw [eq] at cert
  exact ⟨eq,cert⟩

theorem secondBound (g : G) (y : Word) :
    Small (fun l => v.owner l = g ∧
      (v.second (v.owner l)).indicated y l (2*C+10)) 4 := by
  apply ((v.second g).few (v.sep2 g) y).implies
  rintro l ⟨eq,cert⟩
  rw [eq] at cert
  exact ⟨eq,cert⟩

theorem localBound (g : G) (opposite : ¬b.owns g) (valid : b.valid v.owner) :
    Small (fun l => v.owner l = g ∧ v.localBan a b l) 4 := by
  cases a with
  | active _ _ =>
    cases b with
    | active h table =>
      simp only [Part.valid] at valid
      exact valid g opposite
    | passive t => exact v.firstBound g (GSH.Mix.Sectors.digits c m t)
  | passive t =>
    cases b with
    | active _ _ => exact v.secondBound g (GSH.Mix.Sectors.digits c m t)
    | passive u => exact v.firstBound g (GSH.Mix.Sectors.digits c m (t+u))

/-- The proposed active table can be set from the true total before
any choice of fine digits for the physical displacement. -/
def trueList (z : Word) (l : L) : Prop :=
  (v.first (v.owner l)).indicated z l (2*C+10)

theorem trueValid (z : Word) (g : G) :
    (Part.active g (v.trueList z)).valid v.owner := by
  exact fun h _ => v.firstBound h z

theorem trueProof (g : G)
    (firstZero : ∀ h, h ≠ g → ∀ i, i ∈ (v.first h).cols → x i = 0)
    (secondZero : ∀ h, h ≠ g → ∀ i, i ∈ (v.second h).cols → y i = 0)
    (diagonal : ∀ i, i < m → x i + y i = z i) :
    v.rightProof (.active g (v.trueList z)) y := by
  refine ⟨secondZero,?_⟩
  intro l other marked
  apply (v.first (v.owner l)).move (d := 0) marked _ (by omega)
  intro i hi
  rw [←diagonal _ ((v.first _).inside _ hi),firstZero _ other _ hi,Int.zero_add]
  exact Close.refl _ _

def groupBan (s : Part L G × Part L G) (g : G) : Prop := s.1.owns g ∨ s.2.owns g

theorem ownSmall (a : Part L G) : Small a.owns 1 := by
  cases a with
  | active g table =>
    apply Small.unique
    simp [Part.owns]
  | passive _ => exact Small.empty (by simp [Part.owns])

theorem groupSmall (s : Part L G × Part L G) : Small (groupBan s) 2 :=
  (ownSmall s.1).or (ownSmall s.2)

def blocked (S : Part L G × Part L G → Prop) (l : L) : Prop :=
  ∃ s, S s ∧ v.deny s.1 s.2 l

/-- A simultaneous realization budget for one prescribed direct datum.
The available labels per group are given by lists of distinct copies
of that datum. They need not include labels carrying different data. -/
theorem available {J K : Nat} {S : Part L G × Part L G → Prop}
    (short : Small S J) (valid : ∀ s, S s → s.2.valid v.owner)
    (self : G → Prop) (selfSmall : Small self 1)
    (extra : L → Prop) (extraSmall : Small extra K)
    (groups : List G) (nd : groups.Nodup) (length : J*2+1 < groups.length)
    (copies : G → List L)
    (good : ∀ g, g ∈ groups → (copies g).Nodup ∧
        J*4+K < (copies g).length ∧ ∀ l, l ∈ copies g → v.owner l=g) :
    ∃ g l, g ∈ groups ∧ l ∈ copies g ∧ v.owner l=g ∧
      ¬self g ∧ ¬extra l ∧ ¬v.blocked S l := by
  have whole := short.bind (r := groupBan) (fun s _ => groupSmall s)
  obtain ⟨g,hg,ok⟩ := (whole.or selfSmall).avoid nd length
  have free : ∀ s, S s → ¬s.1.owns g ∧ ¬s.2.owns g := by
    intro s hs
    exact ⟨fun x => ok (Or.inl ⟨s,hs,Or.inl x⟩),
           fun x => ok (Or.inl ⟨s,hs,Or.inr x⟩)⟩
  have little := short.bind (r := fun s l => v.owner l=g ∧ v.localBan s.1 s.2 l)
    (fun s hs => v.localBound g (free s hs).2 (valid s hs))
  obtain ⟨distinct,enough,all⟩ := good g hg
  obtain ⟨l,hl,no⟩ := (little.or extraSmall).avoid distinct enough
  have eq := all l hl
  refine ⟨g,l,hg,hl,eq,fun x => ok (Or.inr x),fun x => no (Or.inr x),?_⟩
  rintro ⟨s,hs,ban⟩
  rcases ban with a | b | f
  · rw [eq] at a
    exact (free s hs).1 a
  · rw [eq] at b
    exact (free s hs).2 b
  · exact no (Or.inl ⟨s,hs,eq,f⟩)

end Rules
end GSH.Mix.Fine

