module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
import all Mathlib.CategoryTheory.Limits.Shapes.Products
public import WellDefinedMathlib.Core
public import WellDefinedMathlib.Mathlib.CategoryTheory.Discrete.Basic
public import WellDefinedMathlib.Mathlib.Logic.Embedding.Basic
public import WellDefinedMathlib.Mathlib.Order.SetNotation
public import WellDefinedMathlib.Mathlib.Order.TypeTags

/-!
# Well-definedness tags for `Mathlib.CategoryTheory.Limits.Shapes.Products`

Mirror of `Mathlib.CategoryTheory.Limits.Shapes.Products` (see `scripts/mirror.py`). The imports
and the `--|` lines (a checklist of the declarations of
`Mathlib.CategoryTheory.Limits.Shapes.Products`) are generated; everything else is edited by hand. A
tag goes below the checklist entry of its head.
-/

@[expose] public section

open WellDefined

--| abbrev CategoryTheory.Limits.Fan.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C) : Type (max (max w u) v)
--|   A fan over `f : β → C` consists of a collection of maps from an object `P` to every `f b`.
-- total

--| abbrev CategoryTheory.Limits.Cofan.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C) : Type (max (max w u) v)
--|   A cofan over `f : β → C` consists of a collection of maps from every `f b` to an object `P`.
-- total

--| def CategoryTheory.Limits.Fan.mk.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (P : C) (p : (b : β) → P ⟶ f b) :
--|    CategoryTheory.Limits.Fan f
--|   A fan over `f : β → C` consists of a collection of maps from an object `P` to every `f b`.
-- total

--| def CategoryTheory.Limits.Cofan.mk.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (P : C) (p : (b : β) → f b ⟶ P) :
--|    CategoryTheory.Limits.Cofan f
--|   A cofan over `f : β → C` consists of a collection of maps from every `f b` to an object `P`.
-- total

--| def CategoryTheory.Limits.Fan.proj.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (p : CategoryTheory.Limits.Fan f)
--|    (j : β) : p.pt ⟶ f j
--|   Get the `j`th "projection" in the fan. (Note that the initial letter of `proj` matches the
--|   greek letter in `Cone.π`.)
-- total

--| def CategoryTheory.Limits.Cofan.inj.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (p : CategoryTheory.Limits.Cofan f)
--|    (j : β) : f j ⟶ p.pt
--|   Get the `j`th "injection" in the cofan. (Note that the initial letter of `inj` matches the
--|   greek letter in `Cocone.ι`.)
-- total

--| abbrev CategoryTheory.Limits.HasProduct.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C) : Prop
--|   An abbreviation for `HasLimit (Discrete.functor f)`.
-- total

--| abbrev CategoryTheory.Limits.HasCoproduct.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C) : Prop
--|   An abbreviation for `HasColimit (Discrete.functor f)`.
-- total

--| def CategoryTheory.Limits.Fan.IsLimit.mk.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (t : CategoryTheory.Limits.Fan f)
--|    (lift : (s : CategoryTheory.Limits.Fan f) → s.pt ⟶ t.pt)
--|    (fac :
--|      ∀ (s : CategoryTheory.Limits.Fan f) (j : β),
--|        CategoryTheory.CategoryStruct.comp (lift s) (t.proj j) = s.proj j := by
--|      cat_disch)
--|    (uniq :
--|      ∀ (s : CategoryTheory.Limits.Fan f) (m : s.pt ⟶ t.pt),
--|        (∀ (j : β), CategoryTheory.CategoryStruct.comp m (t.proj j) = s.proj j) →
--|          m = lift s := by
--|      cat_disch) :
--|    CategoryTheory.Limits.IsLimit t
--|   Make a fan `f` into a limit fan by providing `lift`, `fac`, and `uniq` -- just a convenience
--|   lemma to avoid having to go through `Discrete`
-- total

--| def CategoryTheory.Limits.Cofan.IsColimit.mk.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (t : CategoryTheory.Limits.Cofan f)
--|    (lift : (s : CategoryTheory.Limits.Cofan f) → t.pt ⟶ s.pt)
--|    (fac :
--|      ∀ (s : CategoryTheory.Limits.Cofan f) (j : β),
--|        CategoryTheory.CategoryStruct.comp (t.inj j) (lift s) = s.inj j := by
--|      cat_disch)
--|    (uniq :
--|      ∀ (s : CategoryTheory.Limits.Cofan f) (m : t.pt ⟶ s.pt),
--|        (∀ (j : β), CategoryTheory.CategoryStruct.comp (t.inj j) m = s.inj j) →
--|          m = lift s := by
--|      cat_disch) :
--|    CategoryTheory.Limits.IsColimit t
--|   Make a cofan `f` into a colimit cofan by providing `desc`, `fac`, and `uniq` -- just a
--|   convenience lemma to avoid having to go through `Discrete`
-- total

--| def CategoryTheory.Limits.mkFanLimit.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (t : CategoryTheory.Limits.Fan f)
--|    (lift : (s : CategoryTheory.Limits.Fan f) → s.pt ⟶ t.pt)
--|    (fac :
--|      ∀ (s : CategoryTheory.Limits.Fan f) (j : β),
--|        CategoryTheory.CategoryStruct.comp (lift s) (t.proj j) = s.proj j := by
--|      cat_disch)
--|    (uniq :
--|      ∀ (s : CategoryTheory.Limits.Fan f) (m : s.pt ⟶ t.pt),
--|        (∀ (j : β), CategoryTheory.CategoryStruct.comp m (t.proj j) = s.proj j) →
--|          m = lift s := by
--|      cat_disch) :
--|    CategoryTheory.Limits.IsLimit t
--|   **Alias** of `CategoryTheory.Limits.Fan.IsLimit.mk`.
--|
--|   ---
--|
--|   Make a fan `f` into a limit fan by providing `lift`, `fac`, and `uniq` -- just a convenience
--|   lemma to avoid having to go through `Discrete`
-- total

--| def CategoryTheory.Limits.Fan.IsLimit.lift.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {F : β → C} {c : CategoryTheory.Limits.Fan F}
--|    (hc : CategoryTheory.Limits.IsLimit c) {A : C} (f : (i : β) → A ⟶ F i) : A ⟶ c.pt
--|   Constructor for morphisms to the point of a limit fan.
-- total

--| def CategoryTheory.Limits.Cofan.IsColimit.desc.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {F : β → C} {c : CategoryTheory.Limits.Cofan F}
--|    (hc : CategoryTheory.Limits.IsColimit c) {A : C} (f : (i : β) → F i ⟶ A) : c.pt ⟶ A
--|   Constructor for morphisms from the point of a colimit cofan.
-- total

--| def CategoryTheory.Limits.mkCofanColimit.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} (t : CategoryTheory.Limits.Cofan f)
--|    (lift : (s : CategoryTheory.Limits.Cofan f) → t.pt ⟶ s.pt)
--|    (fac :
--|      ∀ (s : CategoryTheory.Limits.Cofan f) (j : β),
--|        CategoryTheory.CategoryStruct.comp (t.inj j) (lift s) = s.inj j := by
--|      cat_disch)
--|    (uniq :
--|      ∀ (s : CategoryTheory.Limits.Cofan f) (m : t.pt ⟶ s.pt),
--|        (∀ (j : β), CategoryTheory.CategoryStruct.comp (t.inj j) m = s.inj j) →
--|          m = lift s := by
--|      cat_disch) :
--|    CategoryTheory.Limits.IsColimit t
--|   **Alias** of `CategoryTheory.Limits.Cofan.IsColimit.mk`.
--|
--|   ---
--|
--|   Make a cofan `f` into a colimit cofan by providing `desc`, `fac`, and `uniq` -- just a
--|   convenience lemma to avoid having to go through `Discrete`
-- total

--| abbrev CategoryTheory.Limits.HasProductsOfShape.{v, u_1, u_2} (β : Type v) (C : Type u_1)
--|    [CategoryTheory.Category.{u_2, u_1} C] : Prop
--|   An abbreviation for `HasLimitsOfShape (Discrete f)`.
-- total

--| abbrev CategoryTheory.Limits.HasCoproductsOfShape.{v, u_1, u_2} (β : Type v) (C : Type u_1)
--|    [CategoryTheory.Category.{u_2, u_1} C] : Prop
--|   An abbreviation for `HasColimitsOfShape (Discrete f)`.
-- total

--| abbrev CategoryTheory.Limits.piObj.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C)
--|    [CategoryTheory.Limits.HasProduct f] : C
--|   `piObj f` computes the product of a family of elements `f`. (It is defined as an abbreviation
--|   for `limit (Discrete.functor f)`, so for most facts about `piObj f`, you will just use general
--|   facts about limits.)
-- total

--| abbrev CategoryTheory.Limits.sigmaObj.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C)
--|    [CategoryTheory.Limits.HasCoproduct f] : C
--|   `sigmaObj f` computes the coproduct of a family of elements `f`. (It is defined as an
--|   abbreviation for `colimit (Discrete.functor f)`, so for most facts about `sigmaObj f`, you
--|   will just use general facts about colimits.)
-- total

--| abbrev CategoryTheory.Limits.Pi.π.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C) [CategoryTheory.Limits.HasProduct f]
--|    (b : β) : ∏ᶜ f ⟶ f b
--|   The `b`-th projection from the pi object over `f` has the form `∏ᶜ f ⟶ f b`.
-- total

--| abbrev CategoryTheory.Limits.Sigma.ι.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C)
--|    [CategoryTheory.Limits.HasCoproduct f] (b : β) : f b ⟶ ∐ f
--|   The `b`-th inclusion into the sigma object over `f` has the form `f b ⟶ ∐ f`.
-- total

--| def CategoryTheory.Limits.productIsProduct.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C)
--|    [CategoryTheory.Limits.HasProduct f] :
--|    CategoryTheory.Limits.IsLimit
--|      (CategoryTheory.Limits.Fan.mk (∏ᶜ f) (CategoryTheory.Limits.Pi.π f))
--|   The fan constructed of the projections from the product is limiting.
-- total

--| def CategoryTheory.Limits.coproductIsCoproduct.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] (f : β → C)
--|    [CategoryTheory.Limits.HasCoproduct f] :
--|    CategoryTheory.Limits.IsColimit
--|      (CategoryTheory.Limits.Cofan.mk (∐ f) (CategoryTheory.Limits.Sigma.ι f))
--|   The cofan constructed of the inclusions from the coproduct is colimiting.
-- total

--| abbrev CategoryTheory.Limits.Pi.lift.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} [CategoryTheory.Limits.HasProduct f]
--|    {P : C} (p : (b : β) → P ⟶ f b) : P ⟶ ∏ᶜ f
--|   A collection of morphisms `P ⟶ f b` induces a morphism `P ⟶ ∏ᶜ f`.
-- total

--| abbrev CategoryTheory.Limits.Sigma.desc.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C}
--|    [CategoryTheory.Limits.HasCoproduct f] {P : C} (p : (b : β) → f b ⟶ P) : ∐ f ⟶ P
--|   A collection of morphisms `f b ⟶ P` induces a morphism `∐ f ⟶ P`.
-- total

--| def CategoryTheory.Limits.Fan.ext.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} {c₁ c₂ : CategoryTheory.Limits.Fan f}
--|    (e : c₁.pt ≅ c₂.pt)
--|    (w :
--|      ∀ (b : β), c₁.proj b = CategoryTheory.CategoryStruct.comp e.hom (c₂.proj b) := by
--|      cat_disch) :
--|    c₁ ≅ c₂
--|   A version of `Cone.ext` for `Fan`s.
-- total

--| def CategoryTheory.Limits.Cofan.extInv.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C}
--|    {c₁ c₂ : CategoryTheory.Limits.Cofan f} (e : c₁.pt ≅ c₂.pt)
--|    (w : ∀ (b : β), c₁.inj b = CategoryTheory.CategoryStruct.comp (c₂.inj b) e.inv := by
--|      cat_disch) :
--|    c₁ ≅ c₂
--|   A version of `Cocone.ext` for `Cofan`s.
-- total

--| def CategoryTheory.Limits.Fan.extInv.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} {c₁ c₂ : CategoryTheory.Limits.Fan f}
--|    (e : c₁.pt ≅ c₂.pt)
--|    (w :
--|      ∀ (b : β), CategoryTheory.CategoryStruct.comp e.inv (c₁.proj b) = c₂.proj b := by
--|      cat_disch) :
--|    c₁ ≅ c₂
--|   A version of `Cone.ext` for `Fan`s.
-- total

--| def CategoryTheory.Limits.Cofan.ext.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C}
--|    {c₁ c₂ : CategoryTheory.Limits.Cofan f} (e : c₁.pt ≅ c₂.pt)
--|    (w : ∀ (b : β), CategoryTheory.CategoryStruct.comp (c₁.inj b) e.hom = c₂.inj b := by
--|      cat_disch) :
--|    c₁ ≅ c₂
--|   A version of `Cocone.ext` for `Cofan`s.
-- total

--| def CategoryTheory.Limits.Fan.isLimitOfIsIsoPiLift.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : β → C} [CategoryTheory.Limits.HasProduct f]
--|    (c : CategoryTheory.Limits.Fan f)
--|    [hc : CategoryTheory.IsIso (CategoryTheory.Limits.Pi.lift c.proj)] :
--|    CategoryTheory.Limits.IsLimit c
--|   A fan `c` on `f` such that the induced map `c.pt ⟶ ∏ f` is an iso, is a product.
-- total

--| def CategoryTheory.Limits.Cofan.isColimitOfIsIsoSigmaDesc.{w, v, u} {β : Type w}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C] {f : β → C}
--|    [CategoryTheory.Limits.HasCoproduct f] (c : CategoryTheory.Limits.Cofan f)
--|    [hc : CategoryTheory.IsIso (CategoryTheory.Limits.Sigma.desc c.inj)] :
--|    CategoryTheory.Limits.IsColimit c
--|   A cofan `c` on `f` such that the induced map `∐ f ⟶ c.pt` is an iso, is a coproduct.
-- total

--| def CategoryTheory.Limits.Cofan.isColimitTrans.{w₂, v, u, u_1} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X : α → C} (c : CategoryTheory.Limits.Cofan X)
--|    (hc : CategoryTheory.Limits.IsColimit c) {β : α → Type u_1} {Y : (a : α) → β a → C}
--|    (π : (a : α) → (b : β a) → Y a b ⟶ X a)
--|    (hs :
--|      (a : α) →
--|        CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk (X a) (π a))) :
--|    CategoryTheory.Limits.IsColimit
--|      (CategoryTheory.Limits.Cofan.mk c.pt fun x ↦
--|        match x with
--|        | ⟨a, b⟩ => CategoryTheory.CategoryStruct.comp (π a b) (c.inj a))
--|   A coproduct of coproducts is a coproduct
-- total

--| def CategoryTheory.Limits.Pi.map.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f g : β → C}
--|    [CategoryTheory.Limits.HasProduct f] [CategoryTheory.Limits.HasProduct g]
--|    (p : (b : β) → f b ⟶ g b) : ∏ᶜ f ⟶ ∏ᶜ g
--|   Construct a morphism between categorical products (indexed by the same type) from a family of
--|   morphisms between the factors.
-- total

--| def CategoryTheory.Limits.Sigma.map.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f g : β → C}
--|    [CategoryTheory.Limits.HasCoproduct f] [CategoryTheory.Limits.HasCoproduct g]
--|    (p : (b : β) → g b ⟶ f b) : ∐ g ⟶ ∐ f
--|   Construct a morphism between categorical coproducts (indexed by the same type) from a family
--|   of morphisms between the factors.
-- total

--| def CategoryTheory.Limits.Pi.map'.{w, w₂, v, u} {β : Type w} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : α → C} {g : β → C}
--|    [CategoryTheory.Limits.HasProduct f] [CategoryTheory.Limits.HasProduct g]
--|    (p : β → α) (q : (b : β) → f (p b) ⟶ g b) : ∏ᶜ f ⟶ ∏ᶜ g
--|   Construct a morphism between categorical products from a family of morphisms between the
--|   factors.
-- total

--| def CategoryTheory.Limits.Sigma.map'.{w, w₂, v, u} {β : Type w} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f : α → C} {g : β → C}
--|    [CategoryTheory.Limits.HasCoproduct f] [CategoryTheory.Limits.HasCoproduct g]
--|    (p : β → α) (q : (b : β) → g b ⟶ f (p b)) : ∐ g ⟶ ∐ f
--|   Construct a morphism between categorical coproducts from a family of morphisms between the
--|   factors.
-- total

--| def CategoryTheory.Limits.Pi.mapIso.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f g : β → C}
--|    [CategoryTheory.Limits.HasProductsOfShape β C] (p : (b : β) → f b ≅ g b) :
--|    ∏ᶜ f ≅ ∏ᶜ g
--|   Construct an isomorphism between categorical products (indexed by the same type) from a family
--|   of isomorphisms between the factors.
-- total

--| def CategoryTheory.Limits.Sigma.mapIso.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {f g : β → C}
--|    [CategoryTheory.Limits.HasCoproductsOfShape β C] (p : (b : β) → f b ≅ g b) :
--|    ∐ f ≅ ∐ g
--|   Construct an isomorphism between categorical coproducts (indexed by the same type) from a
--|   family of isomorphisms between the factors.
-- total

--| def CategoryTheory.Limits.Pi.cone.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasProduct fun j ↦ X.obj { as := j }] :
--|    CategoryTheory.Limits.Cone X
--|   A limit cone for `X : Discrete α ⥤ C` that is given by `∏ᶜ (fun j => X.obj (Discrete.mk j))`.
-- total

--| def CategoryTheory.Limits.Sigma.cocone.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasCoproduct fun j ↦ X.obj { as := j }] :
--|    CategoryTheory.Limits.Cocone X
--|   A colimit cocone for `X : Discrete α ⥤ C` that is given by `∐ (fun j => X.obj (Discrete.mk
--|   j))`.
-- total

--| def CategoryTheory.Limits.productIsProduct'.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasProduct fun j ↦ X.obj { as := j }] :
--|    CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Pi.cone X)
--|   The cone `Pi.cone X` is a limit cone.
-- total

--| def CategoryTheory.Limits.coproductIsCoproduct'.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasCoproduct fun j ↦ X.obj { as := j }] :
--|    CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Sigma.cocone X)
--|   The cocone `Sigma.cocone X` is a colimit cocone.
-- total

--| def CategoryTheory.Limits.Pi.isoLimit.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasProduct fun j ↦ X.obj { as := j }]
--|    [CategoryTheory.Limits.HasLimit X] :
--|    (∏ᶜ fun j ↦ X.obj { as := j }) ≅ CategoryTheory.Limits.limit X
--|   The isomorphism `∏ᶜ (fun j => X.obj (Discrete.mk j)) ≅ limit X`.
-- total

--| def CategoryTheory.Limits.Sigma.isoColimit.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    (X : CategoryTheory.Functor (CategoryTheory.Discrete α) C)
--|    [CategoryTheory.Limits.HasCoproduct fun j ↦ X.obj { as := j }]
--|    [CategoryTheory.Limits.HasColimit X] :
--|    (∐ fun j ↦ X.obj { as := j }) ≅ CategoryTheory.Limits.colimit X
--|   The isomorphism `∐ (fun j => X.obj (Discrete.mk j)) ≅ colimit X`.
-- total

--| def CategoryTheory.Limits.Pi.whiskerEquiv.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : Type u_1} {K : Type u_2} {f : J → C}
--|    {g : K → C} (e : J ≃ K) (w : (j : J) → g (e j) ≅ f j)
--|    [CategoryTheory.Limits.HasProduct f] [CategoryTheory.Limits.HasProduct g] :
--|    ∏ᶜ f ≅ ∏ᶜ g
--|   Two products which differ by an equivalence in the indexing type, and up to isomorphism in the
--|   factors, are isomorphic.
-- total

--| def CategoryTheory.Limits.Sigma.whiskerEquiv.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {J : Type u_1} {K : Type u_2} {f : J → C}
--|    {g : K → C} (e : J ≃ K) (w : (j : J) → g (e j) ≅ f j)
--|    [CategoryTheory.Limits.HasCoproduct f] [CategoryTheory.Limits.HasCoproduct g] :
--|    ∐ f ≅ ∐ g
--|   Two coproducts which differ by an equivalence in the indexing type, and up to isomorphism in
--|   the factors, are isomorphic.
-- total

--| def CategoryTheory.Limits.piPiIso.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type u_1} (f : ι → Type u_2)
--|    (g : (i : ι) → f i → C) [∀ (i : ι), CategoryTheory.Limits.HasProduct (g i)]
--|    [CategoryTheory.Limits.HasProduct fun i ↦ ∏ᶜ g i] :
--|    (∏ᶜ fun i ↦ ∏ᶜ g i) ≅ ∏ᶜ fun p ↦ g p.fst p.snd
--|   An iterated product is a product over a sigma type.
-- total

--| def CategoryTheory.Limits.sigmaSigmaIso.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type u_1} (f : ι → Type u_2)
--|    (g : (i : ι) → f i → C) [∀ (i : ι), CategoryTheory.Limits.HasCoproduct (g i)]
--|    [CategoryTheory.Limits.HasCoproduct fun i ↦ ∐ g i] :
--|    (∐ fun i ↦ ∐ g i) ≅ ∐ fun p ↦ g p.fst p.snd
--|   An iterated coproduct is a coproduct over a sigma type.
-- total

--| def CategoryTheory.Limits.piComparison.{w, v, v₂, u, u₂} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] (G : CategoryTheory.Functor C D) (f : β → C)
--|    [CategoryTheory.Limits.HasProduct f]
--|    [CategoryTheory.Limits.HasProduct fun b ↦ G.obj (f b)] :
--|    G.obj (∏ᶜ f) ⟶ ∏ᶜ fun b ↦ G.obj (f b)
--|   The comparison morphism for the product of `f`. This is an iso iff `G` preserves the product
--|   of `f`, see `PreservesProduct.ofIsoComparison`.
-- total

--| def CategoryTheory.Limits.sigmaComparison.{w, v, v₂, u, u₂} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] (G : CategoryTheory.Functor C D) (f : β → C)
--|    [CategoryTheory.Limits.HasCoproduct f]
--|    [CategoryTheory.Limits.HasCoproduct fun b ↦ G.obj (f b)] :
--|    (∐ fun b ↦ G.obj (f b)) ⟶ G.obj (∐ f)
--|   The comparison morphism for the coproduct of `f`. This is an iso iff `G` preserves the
--|   coproduct of `f`, see `PreservesCoproduct.ofIsoComparison`.
-- total

--| def CategoryTheory.Limits.Fan.isLimitMapConeEquiv.{v, v₂, u, u₂, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] (F : CategoryTheory.Functor C D) {ι : Type u_1}
--|    (X : ι → C) (c : CategoryTheory.Limits.Fan X) :
--|    CategoryTheory.Limits.IsLimit (F.mapCone c) ≃
--|      CategoryTheory.Limits.IsLimit
--|        (CategoryTheory.Limits.Fan.mk (F.obj c.pt) fun i ↦ F.map (c.proj i))
--|   `F.mapCone c` being limiting is the same as the induced fan being limiting.
-- total

--| def CategoryTheory.Limits.Cofan.isColimitMapCoconeEquiv.{v, v₂, u, u₂, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {D : Type u₂}
--|    [CategoryTheory.Category.{v₂, u₂} D] (F : CategoryTheory.Functor C D) {ι : Type u_1}
--|    (X : ι → C) (c : CategoryTheory.Limits.Cofan X) :
--|    CategoryTheory.Limits.IsColimit (F.mapCocone c) ≃
--|      CategoryTheory.Limits.IsColimit
--|        (CategoryTheory.Limits.Cofan.mk (F.obj c.pt) fun i ↦ F.map (c.inj i))
--|   `F.mapCocone c` being colimiting is the same as the induced cofan being colimiting.
-- total

--| abbrev CategoryTheory.Limits.HasProducts.{w, v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] : Prop
--|   An abbreviation for `Π J, HasLimitsOfShape (Discrete J) C`
-- total

--| abbrev CategoryTheory.Limits.HasCoproducts.{w, v, u} (C : Type u)
--|    [CategoryTheory.Category.{v, u} C] : Prop
--|   An abbreviation for `Π J, HasColimitsOfShape (Discrete J) C`
-- total

--| def CategoryTheory.Limits.piConst.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasProducts C] :
--|    CategoryTheory.Functor C (CategoryTheory.Functor Type wᵒᵖ C)
--|   The functor sending `(X, n)` to the product of copies of `X` indexed by `n`.
-- total

--| def CategoryTheory.Limits.piConstAdj.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasProducts C] (X : C) :
--|    (CategoryTheory.Limits.piConst.obj X).rightOp ⊣ CategoryTheory.yoneda.obj X
--|   `n ↦ ∏ₙ X` is left adjoint to `Hom(-, X)`.
-- total

--| def CategoryTheory.Limits.sigmaConst.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasCoproducts C] :
--|    CategoryTheory.Functor C (CategoryTheory.Functor (Type w) C)
--|   The functor sending `(X, n)` to the coproduct of copies of `X` indexed by `n`.
-- total

--| def CategoryTheory.Limits.sigmaConstAdj.{v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasCoproducts C] (X : C) :
--|    CategoryTheory.Limits.sigmaConst.obj X ⊣ CategoryTheory.coyoneda.obj (Opposite.op X)
--|   `n ↦ ∐ₙ X` is left adjoint to `Hom(X, -)`.
-- total

--| def CategoryTheory.Limits.limitConeOfUnique.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Unique β] (f : β → C) :
--|    CategoryTheory.Limits.LimitCone (CategoryTheory.Discrete.functor f)
--|   The limit cone for the product over an index type with exactly one term.
-- total

--| def CategoryTheory.Limits.colimitCoconeOfUnique.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Unique β] (f : β → C) :
--|    CategoryTheory.Limits.ColimitCocone (CategoryTheory.Discrete.functor f)
--|   The colimit cocone for the coproduct over an index type with exactly one term.
-- total

--| def CategoryTheory.Limits.productUniqueIso.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Unique β] (f : β → C) : ∏ᶜ f ≅ f default
--|   A product over an index type with exactly one term is just the object over that term.
-- total

--| def CategoryTheory.Limits.coproductUniqueIso.{w, v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Unique β] (f : β → C) : ∐ f ≅ f default
--|   A coproduct over an index type with exactly one term is just the object over that term.
-- total

--| def CategoryTheory.Limits.Fan.isLimitMkOfUnique.{v, u, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C} (e : X ≅ Y) (J : Type u_1) [Unique J] :
--|    CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fan.mk X fun x ↦ e.hom)
--|   Any isomorphism is the projection from a single object product.
-- total

--| def CategoryTheory.Limits.Cofan.isColimitMkOfUnique.{v, u, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {X Y : C} (e : X ≅ Y) (J : Type u_1) [Unique J] :
--|    CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk X fun x ↦ e.inv)
--|   Any isomorphism is the projection from a single object product.
-- total

--| def CategoryTheory.Limits.Pi.reindex.{w, w', v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {γ : Type w'} (ε : β ≃ γ) (f : γ → C)
--|    [CategoryTheory.Limits.HasProduct f] [CategoryTheory.Limits.HasProduct (f ∘ ⇑ε)] :
--|    ∏ᶜ f ∘ ⇑ε ≅ ∏ᶜ f
--|   Reindex a categorical product via an equivalence of the index types.
-- total

--| def CategoryTheory.Limits.Sigma.reindex.{w, w', v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {γ : Type w'} (ε : β ≃ γ) (f : γ → C)
--|    [CategoryTheory.Limits.HasCoproduct f]
--|    [CategoryTheory.Limits.HasCoproduct (f ∘ ⇑ε)] : ∐ f ∘ ⇑ε ≅ ∐ f
--|   Reindex a categorical coproduct via an equivalence of the index types.
-- total

--| def CategoryTheory.Limits.Fan.isLimitEquivOfEquiv.{w, w', v, u} {β : Type w} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {γ : Type w'} (ε : β ≃ γ) {f : γ → C}
--|    (c : CategoryTheory.Limits.Fan f) :
--|    CategoryTheory.Limits.IsLimit c ≃
--|      CategoryTheory.Limits.IsLimit
--|        (CategoryTheory.Limits.Fan.mk c.pt fun i ↦ c.proj (ε i))
--|   Being a limiting fan is stable under equivalences in the index type.
-- total

--| def CategoryTheory.Limits.Cofan.isColimitEquivOfEquiv.{w, w', v, u} {β : Type w}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C] {γ : Type w'} (ε : β ≃ γ)
--|    {f : γ → C} (c : CategoryTheory.Limits.Cofan f) :
--|    CategoryTheory.Limits.IsColimit c ≃
--|      CategoryTheory.Limits.IsColimit
--|        (CategoryTheory.Limits.Cofan.mk c.pt fun i ↦ c.inj (ε i))
--|   Being a colimiting cofan is stable under equivalences in the index type.
-- total

--| def CategoryTheory.Limits.isLimitEquivFanOfIsThin.{v, u, v_1, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Quiver.IsThin C] {J : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} J] {K : CategoryTheory.Functor J C}
--|    (c : CategoryTheory.Limits.Cone K) :
--|    CategoryTheory.Limits.IsLimit c ≃
--|      CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fan.mk c.pt c.π.app)
--|   If `K : J ⥤ C` is a diagram with `C` thin, a cone for `K` is limiting if and only if the cone
--|   point is the product of the components.
-- total

--| def CategoryTheory.Limits.isColimitEquivCofanOfIsThin.{v, u, v_1, u_1} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [Quiver.IsThin C] {J : Type u_1}
--|    [CategoryTheory.Category.{v_1, u_1} J] {K : CategoryTheory.Functor J C}
--|    (c : CategoryTheory.Limits.Cocone K) :
--|    CategoryTheory.Limits.IsColimit c ≃
--|      CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk c.pt c.ι.app)
--|   If `K : J ⥤ C` is a diagram with `C` thin, a cone for `K` is limiting if and only if the cone
--|   point is the product of the components.
-- total

--| def CategoryTheory.Limits.Fan.IsLimit.prod.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type u_1} {ι' : Type u_2} {X : ι → ι' → C}
--|    (c : (i : ι) → CategoryTheory.Limits.Fan fun j ↦ X i j)
--|    (hc : (i : ι) → CategoryTheory.Limits.IsLimit (c i))
--|    (c' : CategoryTheory.Limits.Fan fun i ↦ (c i).pt)
--|    (hc' : CategoryTheory.Limits.IsLimit c') :
--|    CategoryTheory.Limits.IsLimit
--|      (CategoryTheory.Limits.Fan.mk c'.pt fun p ↦
--|        CategoryTheory.CategoryStruct.comp (c'.proj p.1) ((c p.1).proj p.2))
--|   A product over products is a product indexed by a product.
-- total

--| def CategoryTheory.Limits.Cofan.IsColimit.prod.{v, u, u_1, u_2} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] {ι : Type u_1} {ι' : Type u_2} {X : ι → ι' → C}
--|    (c : (i : ι) → CategoryTheory.Limits.Cofan fun j ↦ X i j)
--|    (hc : (i : ι) → CategoryTheory.Limits.IsColimit (c i))
--|    (c' : CategoryTheory.Limits.Cofan fun i ↦ (c i).pt)
--|    (hc' : CategoryTheory.Limits.IsColimit c') :
--|    CategoryTheory.Limits.IsColimit
--|      (CategoryTheory.Limits.Cofan.mk c'.pt fun p ↦
--|        CategoryTheory.CategoryStruct.comp ((c p.1).inj p.2) (c'.inj p.1))
--|   A coproduct over coproducts is a coproduct indexed by a product.
-- total

--| def CategoryTheory.Limits.Pi.functor.{w₂, v, u} (α : Type w₂) {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasProductsOfShape α C] :
--|    CategoryTheory.Functor (α → C) C
--|   The functor `(f : α → C) ↦ ∏ᶜ f`.
-- total

--| def CategoryTheory.Limits.Sigma.functor.{w₂, v, u} (α : Type w₂) {C : Type u}
--|    [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Limits.HasCoproductsOfShape α C] : CategoryTheory.Functor (α → C) C
--|   The functor `(f : α → C) ↦ ∐ f`.
-- total

--| def CategoryTheory.Limits.Pi.functorπ.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasProductsOfShape α C]
--|    (a : α) : CategoryTheory.Limits.Pi.functor α ⟶ CategoryTheory.Pi.eval (fun x ↦ C) a
--|   The natural transformation induced by `Pi.π`.
-- total

--| def CategoryTheory.Limits.Sigma.functorι.{w₂, v, u} {α : Type w₂} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasCoproductsOfShape α C]
--|    (a : α) :
--|    CategoryTheory.Pi.eval (fun x ↦ C) a ⟶ CategoryTheory.Limits.Sigma.functor α
--|   The natural transformation induced by `Sigma.ι`.
-- total

--| def CategoryTheory.Limits.piEquivalenceFunctorDiscreteCompLim.{w₂, v, u} (α : Type w₂)
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Limits.HasProductsOfShape α C] :
--|    (CategoryTheory.piEquivalenceFunctorDiscrete α C).functor.comp
--|        CategoryTheory.Limits.lim ≅
--|      CategoryTheory.Limits.Pi.functor α
--|   Up to pre-composing with an equivalence of categories, `Pi.functor` is isomorphic to `lim`.
-- total

--| def CategoryTheory.Limits.piEquivalenceFunctorDiscreteCompColim.{w₂, v, u} (α : Type w₂)
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Limits.HasCoproductsOfShape α C] :
--|    (CategoryTheory.piEquivalenceFunctorDiscrete α C).functor.comp
--|        CategoryTheory.Limits.colim ≅
--|      CategoryTheory.Limits.Sigma.functor α
--|   Up to pre-composing with an equivalence of categories, `Sigma.functor` is isomorphic to
--|   `colim`.
-- total

--| def CategoryTheory.Limits.Pi.constCompPiIsoConst.{w₂, v, u, v_1, u_1} {α : Type w₂}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Limits.HasProductsOfShape α C] {I : α → Type u_1}
--|    [(i : α) → CategoryTheory.Category.{v_1, u_1} (I i)] (X : α → C) :
--|    (CategoryTheory.Functor.pi fun i ↦
--|            (CategoryTheory.Functor.const (I i)).obj (X i)).comp
--|        (CategoryTheory.Limits.Pi.functor α) ≅
--|      (CategoryTheory.Functor.const ((i : α) → I i)).obj (∏ᶜ X)
--|   The `∏ᶜ` functor composed with the pointwise constant functor `Π i, I i ⥤ (α → C)` is
--|   isomorphic to the constant functor with value `∏ᶜ X`.
-- total

--| def CategoryTheory.Limits.Sigma.constCompSigmaIsoConst.{w₂, v, u, v_1, u_1} {α : Type w₂}
--|    {C : Type u} [CategoryTheory.Category.{v, u} C]
--|    [CategoryTheory.Limits.HasCoproductsOfShape α C] {I : α → Type u_1}
--|    [(i : α) → CategoryTheory.Category.{v_1, u_1} (I i)] (X : α → C) :
--|    (CategoryTheory.Functor.pi fun i ↦
--|            (CategoryTheory.Functor.const (I i)).obj (X i)).comp
--|        (CategoryTheory.Limits.Sigma.functor α) ≅
--|      (CategoryTheory.Functor.const ((i : α) → I i)).obj (∐ X)
--|   The `∐` functor composed with the pointwise constant functor `Π i, I i ⥤ (α → C)` is
--|   isomorphic to the constant functor with value `∐ X`.
-- total

--| def CategoryTheory.Limits.piFunctor.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasProducts C] :
--|    CategoryTheory.Functor C (CategoryTheory.Functor Type wᵒᵖ C)
--|   The functor `C ⥤ (Type w)ᵒᵖ ⥤ C` which sends `X : C` and `α : Type w` to the product of copies
--|   of `X` indexed by `α`.
-- total

--| def CategoryTheory.Limits.sigmaFunctor.{w, v, u} {C : Type u}
--|    [CategoryTheory.Category.{v, u} C] [CategoryTheory.Limits.HasCoproducts C] :
--|    CategoryTheory.Functor C (CategoryTheory.Functor (Type w) C)
--|   The functor `C ⥤ Type w ⥤ C` which sends `X : C` and `α : Type w` to the coproduct of copies
--|   of `X` indexed by `α`.
-- total

/-! ## Tags of operations not declared in this module -/
