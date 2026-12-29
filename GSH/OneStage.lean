module

public import GSH.Fields

@[expose] public section

/-!
The one-stage report on tuples. The only dependencies between components
on agreements are made explicit in the tag. The tests L and R quantify
only over data known on the corresponding side.
-/

set_option autoImplicit false
namespace GSH.Signals
open Count Pack Layers
variable {C D E : Type} {δ : Int} {k : Nat}

open Classical in
noncomputable def combine (S : C → Prop) (fallback : Answer C) : Answer C :=
  if h : ∃ a, S a then
    if ∀ b, S b → b=h.choose then some (h.choose,h.choose) else none
  else fallback

theorem combine_unique {S : C → Prop} {a : C} (h : S a) (u : ∀ b, S b → b=a)
    (f : Answer C) : combine S f = some (a,a) := by
  unfold combine
  split
  next e =>
    have eq := u _ e.choose_spec
    rw [ite_eq_left (fun b k => (u b k).trans eq.symm),eq]
  next e => exact False.elim (e ⟨a,h⟩)

theorem combine_empty {S : C → Prop} (h : ∀ a, ¬ S a) (f : Answer C) :
    combine S f = f := by
  unfold combine
  rw [dite_eq_right (show ¬ ∃ a, S a from fun ⟨i,e⟩ => h i e)]

structure Layout (C D : Type) (δ : Int) (k : Nat) where
  hc : Listed C
  hδ : 0 ≤ δ
  cyc : Cyclic.Separated C δ
  pal : Palette C δ
  A : Tags C (Data C D cyc.m) k

theorem layout (hc : Listed C) (hd : Listed D) (hδ : 0 ≤ δ) (k : Nat) :
    Nonempty (Layout C D δ k) := by
  obtain ⟨cyc⟩ := Cyclic.separated_exists hc δ hδ
  obtain ⟨pal⟩ := palette hc hδ
  obtain ⟨A⟩ := make_tags hc (data_listed hc hd cyc.m) k
  exact ⟨hc,hδ,cyc,pal,A⟩

namespace Layout

variable (G : Layout C D δ k)
abbrev T := G.A.T
abbrev J := Fin G.A.l
abbrev Q := Check G.T
abbrev I := Unit ⊕ G.J ⊕ (C × G.J × G.Q)
abbrev X := Vec G.I

def first : G.I := .inl ()
def bit (j : G.J) : G.I := .inr (.inl j)
def layer (a : C) (j : G.J) (q : G.Q) : G.I := .inr (.inr (a,j,q))
def anchor (u : G.T) : Int := (G.A.data u).2.2.1.val
def lab (u : G.T) : C := (G.A.data u).1
def aux (u : G.T) : D := (G.A.data u).2.1
def claim (u : G.T) : Answer C := (G.A.data u).2.2.2

theorem idx : Listed G.I := by
  have n := G.A.listed
  have q : Listed G.Q := n.prod (n.prod (n.prod n))
  exact Listed.sumType ⟨[()],fun i => by cases i; simp⟩
    ((Listed.fin _).sumType (G.hc.prod ((Listed.fin _).prod q)))

theorem anchor_digit (u : G.T) : Digit G.cyc.m (G.anchor u) := by
  have := (G.A.data u).2.2.1.isLt
  unfold Digit anchor
  omega

theorem z : Digit G.pal.B 0 := ⟨Int.le_refl _,G.pal.pos⟩

open Classical in
noncomputable def role (a : C) (j : G.J) (u : G.T) : Role :=
  if G.lab u=a then .inner else if G.A.bits u j then .extR else .extL

def d (_ : Layout C D δ k) := 101*(δ+1)

theorem pos : 0 < G.d := by have := G.hδ; unfold d; omega

theorem big : δ < G.d := by have := G.hδ; unfold d; omega

noncomputable def box (a : C) (j : G.J) :=
  Layers.build G.pos G.big (G.role a j)

def radix : G.I → Int
  | .inl _ => G.cyc.m
  | .inr (.inl _) => G.pal.B
  | .inr (.inr _) => 28*G.d

def base : Base G.I := by
  refine ⟨G.radix,?_⟩
  rintro (_|(_|_))
  · have := G.cyc.big
    have := G.hδ
    change 0 < G.cyc.m
    omega
  · exact G.pal.pos
  · have := G.pos
    change 0 < 28*G.d
    omega

noncomputable def digit (u : G.T) : (i : G.I) → Sides (G.radix i)
  | .inl _ => Sides.left (G.anchor_digit u)
  | .inr (.inl j) =>
    if G.A.bits u j then Sides.right (G.pal.digit (G.lab u)) else Sides.left G.z
  | .inr (.inr (a,j,q)) => (G.box a j).dig q u

def rawL (u : G.T) (x : G.X) := ∀ i, (G.digit u i).L (x i)
def rawR (u : G.T) (y : G.X) := ∀ i, (G.digit u i).R (y i)
def H (x : G.X) (a : C) (j : G.J) := (G.box a j).H fun q => x (G.layer a j q)

noncomputable def pattern (x : G.X) : Pattern C G.A.l :=
  fun j => classify G.pal (x (G.bit j))

def pass (x : G.X) (a : C) := popular (G.pattern x) a ∧ ∀ j, G.H x a j

noncomputable def read (x : G.X) :=
  combine (G.pass x) (Cyclic.read G.cyc (x G.first))

noncomputable def leftPattern (u : G.T) (x : G.X) : Pattern C G.A.l :=
  fun j => classify G.pal (x (G.bit j) + G.pal.mark (G.lab u))

def L (u : G.T) (x : G.X) : Prop :=
  G.rawL u x ∧ G.cyc.left (G.lab u) (G.anchor u) ∧
  G.A.table u = want (G.leftPattern u x) (G.A.bits u) ∧
  ∀ a j, G.A.bits u j = true → checks (G.A.prop u) a j (G.H x a j)

def R (u : G.T) (y : G.X) : Prop :=
  G.rawR u y ∧ G.cyc.right (G.lab u) (y G.first) ∧
  ¬present (G.A.prop u) (G.lab u) ∧ omits (G.claim u) (G.lab u) ∧
  (∀ a, present (G.A.prop u) a ↔
    2*G.A.l ≤ 9*((G.A.table u a).val+partialHits (G.pattern y) (G.A.bits u) false a)) ∧
  (∀ a j, G.A.bits u j = false → checks (G.A.prop u) a j (G.H y a j)) ∧
  combine (passing (G.A.prop u)) (Cyclic.read G.cyc (G.anchor u+y G.first)) = G.claim u

variable {G} {u v : G.T} {x y : G.X} {a : C} {j : G.J}

theorem anchor_known (h : G.rawL u x) : x G.first = G.anchor u := h G.first

theorem zero_bit (h : G.rawL u x) (b : G.A.bits u j=false) : x (G.bit j)=0 := by
  have k := h (G.bit j)
  simp only [bit,digit,b,Bool.false_eq_true,↓reduceIte] at k
  exact k

theorem one_bit (g : G.rawR u y) (b : G.A.bits u j=true) :
    y (G.bit j)=G.pal.mark (G.lab u) := by
  have k := g (G.bit j)
  simp only [bit,digit,b,↓reduceIte] at k
  exact k

theorem zero_layer (h : G.rawL u x) (n : G.lab u ≠ a)
    (b : G.A.bits u j=false) (q : G.Q) : x (G.layer a j q)=0 :=
  (G.box a j).external q u |>.1 (by simp [role,n,b]) _ (h (G.layer a j q))

theorem one_layer (g : G.rawR u y) (n : G.lab u ≠ a)
    (b : G.A.bits u j=true) (q : G.Q) : y (G.layer a j q)=0 :=
  (G.box a j).external q u |>.2 (by simp [role,n,b]) _ (g (G.layer a j q))

theorem lp (g : G.rawR u y) (x : G.X) :
    ∀ j, G.A.bits u j=true → G.leftPattern u x j=G.pattern (valSum x y) j := by
  intro j b
  simp only [leftPattern,pattern,valSum,one_bit g b]

theorem rp (h : G.rawL u x) (y : G.X) :
    ∀ j, G.A.bits u j=false → G.pattern y j=G.pattern (valSum x y) j := by
  intro j b
  simp only [pattern,valSum,zero_bit h b,Int.zero_add]

theorem left_check (g : G.rawR u y) (x : G.X) (n : ¬present (G.A.prop u) (G.lab u))
    (b : G.A.bits u j=true) :
    checks (G.A.prop u) a j (G.H x a j) ↔ checks (G.A.prop u) a j (G.H (valSum x y) a j) := by
  by_cases e : G.lab u=a
  · subst a
    have p : G.A.prop u (G.lab u) = none := Classical.byContradiction n
    simp [checks,passing,p]
  have t : (fun q => valSum x y (G.layer a j q)) = (fun q => x (G.layer a j q)) :=
    funext fun q => by simp only [valSum,one_layer g e b q,Int.add_zero]
  unfold H
  rw [t]

theorem right_check (h : G.rawL u x) (y : G.X) (n : ¬present (G.A.prop u) (G.lab u))
    (b : G.A.bits u j=false) :
    checks (G.A.prop u) a j (G.H y a j) ↔ checks (G.A.prop u) a j (G.H (valSum x y) a j) := by
  by_cases e : G.lab u=a
  · subst a
    have p : G.A.prop u (G.lab u) = none := Classical.byContradiction n
    simp [checks,passing,p]
  have t : (fun q => valSum x y (G.layer a j q)) = (fun q => y (G.layer a j q)) :=
    funext fun q => by simp only [valSum,zero_layer h e b q,Int.zero_add]
  unfold H
  rw [t]

theorem valid_prop (h : G.rawL u x) (g : G.rawR u y)
    (table : G.A.table u=want (G.leftPattern u x) (G.A.bits u)) (a : C) :
    (2*G.A.l ≤ 9*((G.A.table u a).val+partialHits (G.pattern y) (G.A.bits u) false a)) ↔
    popular (G.pattern (valSum x y)) a := by
  rw [table,hits_split (lp g x) (rp h y)]
  rfl

theorem realized (z : G.X) (u : G.T)
    (p : ∀ a, present (G.A.prop u) a ↔ popular (G.pattern z) a)
    (t : ∀ a j, checks (G.A.prop u) a j (G.H z a j)) :
    combine (passing (G.A.prop u)) (Cyclic.read G.cyc (z G.first)) = G.read z := by
  have f : passing (G.A.prop u) = G.pass z := by
    funext a
    apply propext
    rw [certified (t a),p]
    rfl
  rw [f]
  rfl

theorem agree (h : G.L u x) (g : G.R u y) :
    (∀ i, Digit (G.base.B i) (x i+y i)) ∧
    G.read (valSum x y) = G.claim u ∧ omits (G.claim u) (G.lab u) := by
  obtain ⟨r,_,tab,lh⟩ := h
  obtain ⟨s,_,no,om,p,rh,w⟩ := g
  have pp (a : C) := (p a).trans (valid_prop r s tab a)
  have checks_ok (a : C) (j : G.J) : checks (G.A.prop u) a j (G.H (valSum x y) a j) := by
    cases b : G.A.bits u j
    · exact (right_check r y no b).mp (rh a j b)
    · exact (left_check s x no b).mp (lh a j b)
  refine ⟨fun i => (G.digit u i).good (r i) (s i),?_,om⟩
  rw [← realized _ _ pp checks_ok]
  simpa only [valSum,anchor_known r] using w

theorem both (h : G.rawL u x) (g : G.rawR u y)
    (cl : G.cyc.left (G.lab u) (G.anchor u))
    (cr : G.cyc.right (G.lab u) (y G.first))
    (not_pop : ¬ popular (G.pattern (valSum x y)) (G.lab u))
    (om : omits (G.claim u) (G.lab u))
    (tab : G.A.table u=want (G.pattern (valSum x y)) (G.A.bits u))
    (pp : ∀ a, present (G.A.prop u) a ↔ popular (G.pattern (valSum x y)) a)
    (ok : ∀ a j, checks (G.A.prop u) a j (G.H (valSum x y) a j))
    (rep : G.read (valSum x y)=G.claim u) :
    G.L u x ∧ G.R u y := by
  have table := tab.trans (want_eq (lp g x)).symm
  have no : ¬present (G.A.prop u) (G.lab u) := fun c => not_pop ((pp _).mp c)
  refine ⟨⟨h,cl,table,fun a j b => (left_check g x no b).mpr (ok a j)⟩,
    g,cr,no,om,fun a => (pp a).trans (valid_prop h g table a).symm,
    fun a j b => (right_check h y no b).mpr (ok a j),?_⟩
  have c := (realized _ _ pp ok).trans rep
  simpa only [valSum,anchor_known h] using c

theorem inner (a : C) (j : G.J) (n : G.lab u=a) :
    G.role a j u=Role.inner := by simp [role,n]

theorem diff_role (u : G.T) (a : C) (j : G.J) (b : G.A.bits u j=false) :
    G.role a j u = .inner ∨ G.role a j u = .extL := by
  by_cases he : G.lab u=a <;> simp [role,he,b]

theorem diff_role' (u : G.T) (a : C) (j : G.J) (b : G.A.bits u j=true) :
    G.role a j u = .inner ∨ G.role a j u = .extR := by
  by_cases he : G.lab u=a <;> simp [role,he,b]

theorem other (u v : G.T) (a : C) (j : G.J) (e : G.A.bits u j=false)
    (f : G.A.bits v j=true) (k : ¬ (G.lab u=a ∧ G.lab v=a)) :
    otherPair (G.role a j) u v := by
  refine ⟨diff_role u a j e,diff_role' v a j f,?_⟩
  by_cases he : G.lab u=a
  · have ne : G.lab v≠a := fun g => k ⟨he,g⟩
    exact Or.inr (by simp [role,ne,f])
  · exact Or.inl (by simp [role,he,e])

theorem cross (ne : u ≠ v) (h : G.L u x) (g : G.R v y) {z : G.X}
    (c : ∀ i, Close (G.base.B i) δ (x i+y i) (z i)) :
    G.read z = some (G.lab u,G.lab v) := by
  have d := G.A.apart ne
  obtain ⟨i,e,f⟩ := good_bit G.A.pos d
  have raw (a : C) (j : G.J) (q : G.Q) :
      ∃ x' y', ((G.box a j).dig q u).L x' ∧ ((G.box a j).dig q v).R y' ∧
        Close (28*G.d) δ (x'+y') (z (G.layer a j q)) :=
    ⟨_,_,h.1 (G.layer a j q),g.1 (G.layer a j q),c (G.layer a j q)⟩
  have fail (a : C) (k : ¬ (G.lab u=a ∧ G.lab v=a)) : ¬G.pass z a := by
    intro p
    exact (G.box a i).miss (z:=fun q => z (G.layer a i q))
      (other u v a i e f k) (raw a i) (p.2 i)
  by_cases b : G.lab u=G.lab v
  · have p : popular (G.pattern z) (G.lab v) := by
      apply diff_implies _ d
      intro j ej fj
      have eq := c (G.bit j)
      rw [zero_bit h.1 ej,one_bit g.1 fj,Int.zero_add] at eq
      exact classify_eq G.pal eq
    have pp : G.pass z (G.lab v) := by
      refine ⟨p,?_⟩
      intro j
      exact (G.box (G.lab v) j).hit (z:=fun q => z (G.layer (G.lab v) j q))
        ⟨ne,inner _ _ b,inner _ _ rfl⟩ (raw (G.lab v) j)
    have uq (a : C) (ha : G.pass z a) : a=G.lab v := by
      apply Classical.byContradiction
      intro t
      exact fail _ (fun q => t q.2.symm) ha
    rw [read,combine_unique pp uq,b]
  · have no (a : C) := fail a (fun q => b (q.1.trans q.2.symm))
    rw [read,combine_empty no]
    have eq := c G.first
    rw [anchor_known h.1] at eq
    exact Cyclic.read_cross G.cyc b h.2.1 g.2.1 eq

def bitRequest (G : Layout C D δ k) : G.I → Option G.J
  | .inl _ => none
  | .inr (.inl j) => some j
  | .inr (.inr (_,j,_)) => some j

def avoidLab (G : Layout C D δ k) : G.I → Option C
  | .inr (.inr (a,_,_)) => some a
  | _ => none

theorem fixed (h : G.rawL u x) {js : List G.I}
    (n : G.lab u ∉ js.filterMap G.avoidLab)
    (zeros : ∀ j ∈ js.filterMap G.bitRequest, G.A.bits u j=false) :
    ∀ i ∈ js, ∀ x', G.L u x' → x' i=x i := by
  rintro (_|(j|⟨a,j,q⟩)) hi x' h'
  · exact (anchor_known h'.1).trans (anchor_known h).symm
  · have e := zeros j (List.mem_filterMap.mpr ⟨_,hi,rfl⟩)
    exact (zero_bit h'.1 e).trans (zero_bit h e).symm
  · have e := zeros j (List.mem_filterMap.mpr ⟨_,hi,rfl⟩)
    have neq : G.lab u ≠ a := by
      intro eq
      apply n
      rw [eq]
      exact List.mem_filterMap.mpr ⟨_,hi,rfl⟩
    exact (zero_layer h'.1 neq e q).trans (zero_layer h neq e q).symm

theorem split (u : G.T) (z : G.X) (d : ∀ i, Digit (G.base.B i) (z i)) :
    ∃ x y, G.rawL u x ∧ G.rawR u y ∧ valSum x y=z := by
  let h := fun i => (G.digit u i).full (t:=z i) (d i)
  let x := fun i => (h i).choose
  let y := fun i => (h i).choose_spec.choose
  exact ⟨x,y,fun i => (h i).choose_spec.choose_spec.1,
    fun i => (h i).choose_spec.choose_spec.2.1,
    funext fun i => (h i).choose_spec.choose_spec.2.2⟩

theorem cover {π : C → E} (he : enough π k) (z : G.X)
    (d : ∀ i, Digit (G.base.B i) (z i))
    (e : E) (v : D) (js : List G.I) (hjs : js.length ≤ k) :
    ∃ u x y, π (G.lab u)=e ∧ G.aux u=v ∧ G.L u x ∧ G.R u y ∧ valSum x y=z ∧
      ∀ i ∈ js, ∀ x', G.L u x' → x' i=x i := by
  obtain ⟨a,pr,notP,om,avoid⟩ := available G.hc he G.A.pos e (G.pattern z) (G.read z)
    (js.filterMap G.avoidLab) (Nat.le_trans (List.length_filterMap_le ..) hjs)
  obtain ⟨b,lo,hi,cl,cr⟩ := G.cyc.full a (z G.first)
  let bb : Fin G.cyc.m.toNat := ⟨b.toNat,by omega⟩
  obtain ⟨s,sp,sc⟩ := propose (popular (G.pattern z)) (G.H z)
  obtain ⟨u,labels,prop,tab,zeros⟩ :=
    G.A.cover (a,v,bb,G.read z) s (G.pattern z) (js.filterMap G.bitRequest)
      (Nat.le_trans (List.length_filterMap_le ..) hjs)
  have label : G.lab u=a := by rw [lab,labels]
  have aux : G.aux u=v := by rw [aux,labels]
  have claim : G.claim u=G.read z := by rw [claim,labels]
  have anchor : G.anchor u=b := by simp only [anchor,labels,bb,Int.toNat_of_nonneg lo]
  obtain ⟨x,y,h,g,eq⟩ := split u z d
  have yy : y G.first=z G.first-b := by
    have r := congrFun eq G.first
    simp only [valSum,anchor_known h,anchor] at r
    omega
  have ok := both h g (by rw [label,anchor]; exact cl)
    (by rw [label,yy]; exact cr)
    (by rw [label,eq]; exact notP) (by rw [claim,label]; exact om)
    (by rw [eq]; exact tab) (by rw [eq,prop]; exact sp) (by rw [eq,prop]; exact sc)
    (by rw [eq,claim])
  exact ⟨u,x,y,label ▸ pr,aux,ok.1,ok.2,eq,fixed h (by rw [label]; exact avoid) zeros⟩

theorem tuples (G : Layout C D δ k) {π : C → E} (he : enough π k) :
    Nonempty (Tuples E D δ k) := by
  obtain ⟨s,h⟩ := G.idx
  obtain ⟨l,n,_,e⟩ := thin s
  refine ⟨{ C := C, T := G.T, I := G.I, tags := G.A.listed
            seq := l, nd := n, all := fun i => (e i).mpr (h i)
            base := G.base, primary := π, label := G.lab, aux := G.aux
            claim := G.claim, read := G.read, L := G.L, R := G.R
            lb := fun {u x} h i => (G.digit u i).lb (h.1 i)
            rb := fun {u y} h i => (G.digit u i).rb (h.1 i)
            agree := agree, cross := fun n h g c => cross n h g c, cover := cover he }⟩

end Layout
end GSH.Signals

namespace GSH
variable {E D : Type} {r δ : Int} {k c : Nat}

/-- The tuple form of the single-stage signed reporting lemma, with the
table choice and the ability to request arbitrary k left digits. -/
theorem tuple_report (he : Listed E) (hd : Listed D) (p : 0 ≤ δ) (k : Nat) :
    Nonempty (Tuples E D δ k) := by
  obtain ⟨G⟩ := Signals.layout (he.prod (Listed.fin (k+7))) hd p k
  exact G.tuples (Signals.clones E k)

/-- Lemma 2.1, including c distinct copies by carrying the copy number
as an auxiliary field. Both sides can choose their witnesses independently. -/
theorem signed_report (he : Listed E) (hd : Listed D) (r : Int) (k c : Nat) :
    Nonempty (Report E (D × Fin c) r k) := by
  obtain ⟨G⟩ := tuple_report he (hd.prod (Listed.fin c)) (δ:=max 2 r) (by omega) k
  exact ⟨G.asReport (by omega) (by omega)⟩

end GSH
