# Columnar G-Sets — Formalización en Lean 4

Formalización en Lean 4 + Mathlib del artículo **`CG-Sets.tex`**
(*Orbits of Columnar G-Sets: Canonical Forms, Burnside Enumeration, and the JAM Case Study*, Castillo).

---

## 1. Estructura del proyecto

El refactor hizo que el proyecto refleje la jerarquía del artículo:
**columnar G-sets** como objeto primario, **JAM** como instancia concreta.

```
ColumnarGSets/
  Core/
    Chain.lean        Chain A r k (A, r, k libres, sin OptionType)
    Action.lean       MulAction (P x K) (Chain A r k) (P, K libres)
    Order.lean        chainLexLe computable (composicion de piLexLe)
  Orbits/
    Columns.lean      Chain.column, Chain.cols (sobre Fin r, no Fin 3)
    Equivalence.lean  OrbitEquiv (P, K libres)
  Canonical/
    Computable.lean   kappaComputable con foldr
  Instances/
    JAM/
      Instances.lean    JAMK = Bool, LinearOrder (Token Unit), allElems (12 elementos)
      ClosedForms.lean  Verificacion numerica S_PL n
```

## 2. Decisiones de diseño

### 2.1. `JAMK = Bool` (en lugar de `Multiplicative (ZMod 2)`)

`ZMod 2` arrastra la instancia `Field` (`noncomputable`), que bloquea `native_decide`
y `decide`. `Bool` con `Bool.xor` es nativo, decidible, y no requiere `Classical`.
La estructura de grupo es isomorfa a `ZMod 2`.

### 2.2. `Z2.plSmul` trivial (PL vs BU)

El artículo distingue **PL** (planar) de **BU** (buckled) por la acción de `K`
sobre tokens:

- **PL**: `K` solo flipea índices de fila. **Identidad sobre tokens.**
- **BU**: `K` flipea filas **y** sign-flipea tokens.

El módulo actual implementa la acción **PL** (identidad sobre tokens). El sign flip
es específico de BU y requiere una instancia alternativa. Esto es crítico: si se
aplica sign flip a cadenas PL, las cadenas salen del alfabeto `{+0, +j}` (aparecen
`-j`), y los conteos son incorrectos.

### 2.3. `chainLexLe` por composición de `piLexLe`

`chainLexLe` se define componiendo `piLexLe` dos veces (filas y luego cadenas),
en lugar de recurrir directamente sobre `k`. Esto **reutiliza las 4 propiedades
de `piLexLe`** (`refl`, `antisymm`, `total`, `trans`), evitando duplicar pruebas.

## 3. Estado actual

### Verificado

- `Core.Chain`: estructura base con `Fintype`, `CoeFun`, `ext`.
- `Core.Action`: `MulAction (P × K) (Chain A r k)`.
- `Core.Order`: `piLexLe` con sus 4 propiedades. `chainLexLe` como función
  computable con `refl` probado.
- `Orbits.Columns`: `Chain.column` y `Chain.cols` sobre `Fin r`.
- `Orbits.Equivalence`: `OrbitEquiv` y sus 3 propiedades.
- `Canonical.Computable`: `κComputable` con `foldr`.
- `Instances.JAM`: `Token Unit`, `P = Equiv.Perm (Fin 3)`, `K = Bool`,
  `LinearOrder (Token Unit)`, `allElems` (12 elementos).
- **Validación numérica PL**: `numOrbitsPL n = 2, 4, 10` para `n = 2, 3, 4`.

### `jamEquiv_iff_cols` (Teorema 3.10)

Cerrado módulo **1 `sorry` aislado** en `exists_perm_of_cols_eq`.

**Probados** (sin `sorry`):
- `fin3_perm_of_perm`: `[π.symm 0, π.symm 1, π.symm 2]` es permutación de `[0,1,2]`.
- `multiset_perm_of_perm`: `{f (π.symm j)} = {f j}` como multiconjuntos.
- `column_smul_fst`: `((π, 1) • a).column j = a.column (π.symm j)`.
- `cols_smul_perm`: `cols ((π, 1) • a) = cols a`.
- `v_mul_pi_v`: `v * (π, ofAdd 1) = (π, 1)`.
- `v_mul_pi_one`: `v * (π, 1) = (π, ofAdd 1)`.
- `v_sq`: `v * v = 1`.
- `jamEquiv_iff_cols`: dirección (⇒) completa; (⇐) completa módulo
  `exists_perm_of_cols_eq`.

**Pendiente** (1 `sorry`):
- `exists_perm_of_cols_eq`: si `cols a = cols b`, existe `π` con
  `(π, 1) • a = b`. Es el "puente multiset ↔ permutación". Requiere
  convertir `Multiset` a `List`, extraer `Equiv.Perm (Fin 3)` vía
  `List.Perm`, y verificar la acción sobre `Chain`. Trabajo: 1-2 horas.

### Pendiente (deuda)

- **`exists_perm_of_cols_eq`**: 1-2 horas (1 `sorry`).
- **`native_decide` para `n = 5..8`**: configuración Lake con `supportInterpreter`.
  O alternativamente precomputar externamente y añadir como `example` con
  `decide` sobre literales.
- **Modelo BU**: instancia alternativa con `Z2.signSmul` (sign flip real).
  Requiere una copia de `Instances.lean` con `K` que sign-flipea.
- **Lemas estructurales de `chainLexLe`**: `antisymm`, `total`, `trans` sobre
  `Chain A r k`. Composición de `piLexLe_*` con trabajo medio.
- **Instancia `LinearOrder (Chain A r k)`**: depende de los 3 lemas anteriores.

## 4. Comandos

```bash
# Build
lake build

# Verificar sin sorry (excepto el documentado)
grep -rn "sorry" ColumnarGSets/

# Diagnóstico de numOrbitsPL
lake env lean ColumnarGSets/Instances/JAM/Diagnose.lean
```

## 5. Deuda técnica explícita

| Item | Dificultad | Bloquea |
|---|---|---|
| `exists_perm_of_cols_eq` | Media (1-2 h) | Teorema 3.10 completo |
| `native_decide` para `n=5..8` | Configuración Lake | Validación numérica completa |
| Modelo BU con sign flip | Media | Validación BU |
| `chainLexLe_antisymm/total/trans` | Media | Instancia `LinearOrder (Chain)` |
