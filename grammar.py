#!/usr/bin/env python3
"""Base grammar of theory.tex: checks every rule's meaning in lambda-DRT, then writes grammar.tex.
Fails, writing nothing, if a meaning does not have the category that its rule's left side demands."""
import re, os, sys

# ---- semantic categories -------------------------------------------------
def ty(s):
    s = s.replace(' ', ''); p = 0
    def atom():
        nonlocal p
        if s[p] == '(':
            p += 1; r = arrow(); p += 1; return r
        m = re.match(r'var|[teEF]', s[p:]); p += m.end(); return m.group()
    def arrow():
        nonlocal p
        a = atom()
        if p < len(s) and s[p] == '>': p += 1; return (a, arrow())
        return a
    return arrow()
def sub(a, b):                      # a may be used where b is expected
    if a == b or (a, b) == ('var', 'e'): return True
    return isinstance(a, tuple) and isinstance(b, tuple) and sub(b[0], a[0]) and sub(a[1], b[1])
CAT = {'Txt':'t','S':'t','Sd':'t','Fo':'t','Term':'e','Var':'var','Fam':'F','NP':'(e>t)>t','NPp':'(E>t)>t',
 'N':'e>t','Np':'e>t','AP':'e>t','PP':'e>t','VP':'e>t','VPb':'e>t','APc':'E>t','VPp':'E>t','Det':'(e>t)>(e>t)>t',
 'NV':'(var>t>t)>t','Q':'t>t','Dcl':'t>t','Intro':'t>t','Vars':'(var>t>t)>t>t','We':'t>t','Say':'t>t','Def':'e>t','DefA':'e>t'}
# the name of a bound variable fixes its category
VAR = {'x':'e','y':'e','z':'var','p':'t','q':'t','n':'e>t','v':'e>t','X':'E','W':'E>t','k':'var>t>t'}
NEW = {'r':'e','s':'e','u':'e','U':'E'}          # referents a DRS introduces itself

# ---- terms: tuples; ints are slots, strings are variables or referents ----
def L(v, b): return ('lam', v, b)
def A(f, *a): return ('app', f) + a
def D(refs, *conds): return ('drs', refs, conds)
def M(*a): return ('merge',) + a
Not = lambda a: D([], ('not', a)); Imp = lambda a, b: D([], ('imp', a, b)); Or = lambda a, b: D([], ('or', a, b))
Iff = lambda a, b: D([], ('iff', a, b)); Dfi = lambda a, b: D([], ('dfi', a, b)); Dfe = lambda a, b: D([], ('dfe', a, b))
Eq = lambda a, b: ('eq', a, b); Mem = lambda a, b: ('mem', a, b)
Plus = lambda a, b: ('plus', a, b); Star = lambda P, X: ('star', P, X); Col = lambda F: ('col', F)
def Mark(u, d=None): return ('mark', u, d)       # marked referent with optional description

def refs(t):                         # referents introduced at the outermost level of t
    if not isinstance(t, tuple): return {}
    if t[0] == 'merge': return {k: v for d in t[1:] for k, v in refs(d).items()}
    if t[0] == 'drs':
        names = [r[1] if isinstance(r, tuple) else r for r in t[1]]
        return {r: NEW[r] for r in names if r in NEW}
    return {}
def need(a, b, w):
    if not sub(a, b): raise TypeError('%s: %s where %s expected' % (w, a, b))
def typ(t, sl, env):
    if isinstance(t, int): return sl[t]
    if isinstance(t, str): return env[t]
    k = t[0]; R = lambda x, e=env: typ(x, sl, e)
    if k == 'lam': return (ty(VAR[t[1]]), R(t[2], {**env, t[1]: ty(VAR[t[1]])}))
    if k == 'app':
        f = R(t[1])
        for a in t[2:]:
            if not isinstance(f, tuple): raise TypeError('not a function')
            need(R(a), f[0], 'argument'); f = f[1]
        return f
    if k == 'merge' or k == 'drs':
        e = {**env, **refs(t)}                   # referents scope over the whole merge
        if k == 'merge':
            for d in t[1:]: need(typ(d, sl, e), 't', 'merge')
            return 't'
        for r in t[1]:
            if isinstance(r, tuple):
                if r[2] is not None: need(typ(r[2], sl, e), ('e', 't'), 'description')
            elif r not in NEW: need(typ(r, sl, e), 'var', 'referent')
        for c in t[2]: cond(c, sl, e)
        return 't'
    if k == 'plus':
        for a in t[1:]:
            if not (sub(R(a), 'e') or R(a) == 'E'): raise TypeError('sum')
        return 'E'
    if k == 'col': need(R(t[1]), 'F', 'members'); return 'E'
    if k == 'star': need(R(t[1]), ('e', 't'), 'lift'); need(R(t[2]), 'E', 'lift'); return 't'
    raise ValueError(k)
def cond(c, sl, env):
    k = c[0]
    inner = {**env, **refs(c[1])} if k == 'imp' else env   # only the right of => sees the left
    a = [typ(c[1], sl, env)] + [typ(x, sl, inner) for x in c[2:]]
    if k in ('not', 'imp', 'or', 'iff', 'dfi'): [need(x, 't', k) for x in a]
    elif k in ('eq', 'dfe'): [need(x, 'e', k) for x in a]
    elif k == 'mem': need(a[0], 'e', k); need(a[1], 'E', k)
    else: raise ValueError(k)

# ---- rendering ------------------------------------------------------------
def tx(t, p=0):
    if isinstance(t, int): return r'\slot{%d}' % t
    if isinstance(t, str): return t
    k = t[0]; w = lambda s, lvl: s if p <= lvl else '(' + s + ')'
    if k == 'lam': return w(r'\lambda %s.\,%s' % (t[1], tx(t[2])), 0)
    if k == 'app': return tx(t[1], 3) + ''.join('(%s)' % tx(a) for a in t[2:])
    if k == 'merge': return w(r'\sqcup '.join(tx(a, 2) for a in t[1:]), 1)
    if k == 'drs':
        rs = r'\,'.join(r'\mk{%s}' % r[1] + ('' if r[2] is None else '{:}' + tx(r[2], 3)) if isinstance(r, tuple) else tx(r) for r in t[1])
        return r'[%s\mid %s]' % (rs or r'\,', r';'.join(cx(c) for c in t[2]) or r'\,')
    if k == 'plus': return tx(t[1], 2) + r'\oplus ' + tx(t[2], 2)
    if k == 'col': return r'\col{%s}' % tx(t[1])
    if k == 'star': return tx(t[1], 3) + r'^{*}(%s)' % tx(t[2])
OPS = {'imp': r'\Rightarrow ', 'or': r'\lor ', 'iff': r'\Leftrightarrow ', 'dfi': r'\dfi ', 'dfe': r'\dfe ', 'eq': '=', 'mem': r'\in '}
def cx(c): return r'\neg ' + tx(c[1], 2) if c[0] == 'not' else OPS[c[0]].join(tx(x, 2) for x in c[1:])
NAMES = {'Def': r'\cat{Def}', 'DefA': r'{\cat{Def}_{\mathsf{AP}}}', 'NPp': r'{\cat{NP}_{\mathsf{pl}}}', 'Np': r'{\cat{N}_{\mathsf{pl}}}', 'VPp': r'{\cat{VP}_{\mathsf{pl}}}', 'VPb': r'{\cat{VP}_{\mathsf{inf}}}',
 'APc': r'{\cat{AP}_{\mathsf{coll}}}', 'Sd': r'{\cat{S}_{\mathsf{def}}}'}
cat = lambda c: NAMES.get(c, r'\cat{%s}' % c)
def rhs(s):
    out = []
    for part in re.split(r'(<[^>]+>)', s):
        m = re.match(r'<(new-)?(\w+):(\d)>', part)
        if m: out.append(r'$%s%s_{%s}$' % (r'\new' if m[1] else '', cat(m[2]), m[3]))
        else: out.append(part)
    return ''.join(out)

# ---- the grammar: (left side, right side, meaning, source) -----------------
some = L('n', L('v', M(D(['r']), A('n', 'r'), A('v', 'r'))))
every = L('n', L('v', Imp(M(D(['r']), A('n', 'r')), A('v', 'r'))))
no = L('n', L('v', Not(M(D(['r']), A('n', 'r'), A('v', 'r')))))
def bind(b): return L('z', L('p', b))
zp = M(D(['z']), 'p')
B, O = 'book', 'ours'
G = [
('Sentences and clauses', [
 ('Txt', '<S:0>', 0, O), ('Txt', 'a <N:0> <VP:1>', Imp(M(D(['r']), A(0, 'r')), A(1, 'r')), '8.1'),
 ('S', '<Fo:0>', 0, O), ('S', '<NP:0> <VP:1>', A(0, 1), '3.3.7'), ('S', '<NPp:0> <VPp:1>', A(0, 1), O),
 ('S', '<S:0> and <S:1>', M(0, 1), O), ('S', '<S:0> or <S:1>', Or(0, 1), O),
 ('S', 'if <S:0>, then <S:1>; <S:1> if <S:0>', Imp(0, 1), O), ('S', '<S:0> if and only if <S:1>', Iff(0, 1), O),
 ('S', 'it is not the case that <S:0>', Not(0), O),
 ('S', 'there is a <N:0>', M(D(['r']), A(0, 'r')), O), ('S', 'there is no <N:0>', Not(M(D(['r']), A(0, 'r'))), O),
 ('S', 'there is a <NV:0>', A(0, bind(zp)), O), ('S', 'there is no <NV:0>', Not(A(0, bind(zp))), O),
 ('S', '<Q:0>, <S:1>; <S:1> <Q:0>', A(0, 1), O),
 ('Q', 'for every <NV:0>', L('q', A(0, bind(Imp(zp, 'q')))), O), ('Q', 'for some <NV:0>', L('q', A(0, bind(M(D(['z']), 'p', 'q')))), O),
]),
('Noun phrases', [
 ('NP', '<Term:0>', L('v', A('v', 0)), '3.3.7'), ('NP', '<Det:0> <N:1>', A(0, 1), '3.3.7'),
 ('Det', 'some; a', some, '3.3.7'), ('Det', 'every; each', every, '4.2.3'), ('Det', 'no', no, O),
 ('NP', 'a <NV:0>', L('v', A(0, bind(M(D(['z']), 'p', A('v', 'z'))))), O),
 ('NP', 'every <NV:0>', L('v', A(0, bind(Imp(zp, A('v', 'z'))))), O),
 ('NP', 'the <N:0>', L('v', M(D([Mark('u', 0)]), A('v', 'u'))), '8.1'),
 ('NP', 'the <N:0> <Term:1>', L('v', M(D([Mark('u', L('x', M(A(0, 'x'), D([], Eq('x', 1)))))]), A('v', 'u'))), O),
 ('NP', 'it', L('v', M(D([Mark('u')]), A('v', 'u'))), '3.3.2'),
 ('NP', '<NP:0> or <NP:1>', L('v', Or(A(0, 'v'), A(1, 'v'))), O),
 ('NP', 'each of <NPp:0>', L('v', A(0, L('X', Imp(D(['r'], Mem('r', 'X')), A('v', 'r'))))), O),
 ('NP', 'none of <NPp:0>', L('v', A(0, L('X', Not(M(D(['r'], Mem('r', 'X')), A('v', 'r')))))), O),
 ('NPp', '<NP:0> and <NP:1>', L('W', A(0, L('x', A(1, L('y', A('W', Plus('x', 'y'))))))), O),
 ('NPp', '<NPp:0>, <NP:1>', L('W', A(0, L('X', A(1, L('y', A('W', Plus('X', 'y'))))))), O),
 ('NPp', '<Fam:0>', L('W', A('W', Col(0))), O),
 ('NPp', 'they', L('W', M(D([Mark('U')]), A('W', 'U'))), '3.3.6'),
 ('N', '<AP:0> <N:1>', L('x', M(A(1, 'x'), A(0, 'x'))), O), ('N', '<N:0> <PP:1>; <N:0> that <VP:1>', L('x', M(A(0, 'x'), A(1, 'x'))), O),
 ('NV', '<N:0> <Var:1>', L('k', A('k', 1, A(0, 1))), O),
 ('NV', '<NV:0> such that <S:1>', L('k', A(0, bind(A('k', 'z', M('p', 1))))), O),
 ('NV', '<NV:0> that <VP:1>', L('k', A(0, bind(A('k', 'z', M('p', A(1, 'z')))))), O),
]),
('Verb phrases', [
 ('VP', 'is <AP:0>', 0, '3.3.7'), ('VP', 'is not <AP:0>; does not <VPb:0>', L('x', Not(A(0, 'x'))), O),
 ('VP', 'is <NP:0>', L('x', A(0, L('y', D([], Eq('x', 'y'))))), O), ('VP', '<VP:0> and <VP:1>', L('x', M(A(0, 'x'), A(1, 'x'))), O),
 ('VPp', 'are <AP:0>; are <Np:0>; <VPb:0>', L('X', Star(0, 'X')), '3.3.6'), ('VPp', 'are <APc:0>', 0, '3.3.6'),
]),
('Introducing variables and assumptions', [
 ('Txt', '<Intro:0>', A(0, 'BULLET'), '3.5.3'), ('S', '<Intro:0>, <S:1>', A(0, 1), '3.5.3'), ('Sd', '<Intro:0>, <Sd:1>', A(0, 1), O),
 ('Intro', 'for <Dcl:0>; given <Dcl:0>; let <Dcl:0>', 0, '3.5.3'), ('Intro', 'suppose that <S:0>', L('q', Imp(0, 'q')), '3.5.3'),
 ('Dcl', 'a <NV:0>', L('q', A(0, bind(Imp(zp, 'q')))), '3.5.3'),
 ('Dcl', '<Var:0> be a <N:1>', L('q', Imp(M(D([0]), A(1, 0)), 'q')), '3.5.3'),
 ('Dcl', '<Np:0> <Vars:1>', A(1, bind(Imp(M(D(['z']), A(0, 'z')), 'p'))), O),
 ('Dcl', '<Np:0> <Fam:1>', L('q', Imp(M(('dom', 1), Star(0, Col(1))), 'q')), O),
 ('Dcl', '<Dcl:0>, <Dcl:1>', L('q', A(0, A(1, 'q'))), O),
 ('Vars', '<Var:0>', L('k', A('k', 0)), O), ('Vars', '<Vars:0>, <Var:1>', L('k', L('q', A(0, 'k', A('k', 1, 'q')))), O),
]),
('Definitions', [
 ('Txt', '<Sd:0>', 0, '3.5.2'),
 ('Sd', '<Var:0> <Def:1>', A(1, 0), '3.4.2'),
 ('Sd', 'a <NV:0> <Def:1>', A(0, bind(Imp(zp, A(1, 'z')))), '3.4.1'),
 ('Sd', 'a <N:0> <Def:1>', Imp(M(D(['r']), A(0, 'r')), A(1, 'r')), O),
 ('Def', 'is <DefA:0>', 0, O), ('Def', '<new-VP:0> if <S:1>', L('x', Dfi(A(0, 'x'), 1)), '3.4.2'),
 ('Def', '<Def:0> and <Def:1>', L('x', M(A(0, 'x'), A(1, 'x'))), O),
 ('DefA', '<new-AP:0> if <S:1>', L('x', Dfi(A(0, 'x'), 1)), '3.4.2'),
 ('DefA', '<DefA:0>, and <DefA:1>', L('x', M(A(0, 'x'), A(1, 'x'))), O),
 ('Sd', '<NPp:0> are <new-APc:1> if <S:2>; <NPp:0> <new-VPp:1> if <S:2>', A(0, L('X', Dfi(A(1, 'X'), 2))), '3.4.2'),
 ('Sd', 'a <N:0> is <new-AP:1> if it <VP:2>', Imp(M(D(['r']), A(0, 'r')), Dfi(A(1, 'r'), A(2, 'r'))), O),
 ('Sd', 'a <new-N:0> is a <N:1>', Imp(D(['r']), Dfi(A(0, 'r'), A(1, 'r'))), O),
 ('Sd', 'a <new-N:0> is a <NV:1>', Imp(D(['r']), Dfi(A(0, 'r'), A(1, bind(M(D(['z']), 'p', D([], Eq('r', 'z'))))))), O),
 ('Sd', 'the <new-Np:0> <new-NPp:1> are the <Np:2>', Imp(D(['r']), Dfi(A(0, 'r'), A(2, 'r'))), O),
 ('Sd', '<new-Term:0> is <NP:1>', A(1, L('y', Dfe(0, 'y'))), O),
 ('Sd', '<new-Fo:0> if <S:1>; <new-Fo:0> says that <S:1>', Dfi(0, 1), O),
 ('Sd', 'if <S:0>, <We:1>; <We:1> if <S:0>', A(1, 0), '3.4.2'),
 ('We', 'we write <new-Fo:0>', L('p', Dfi(0, 'p')), '3.4.2'), ('We', 'we say <Say:0>', 0, '3.4.2'),
 ('We', '<We:0> and <We:1>', L('p', M(A(0, 'p'), A(1, 'p'))), '3.4.2'),
 ('Say', 'that <Var:0> is <new-AP:1>; that <Var:0> is <new-PP:1>; that <Var:0> <new-VP:1>', L('p', Dfi(A(1, 0), 'p')), '3.4.2'),
 ('Say', '<Say:0> and <Say:1>; <Say:0> or <Say:1>', L('p', M(A(0, 'p'), A(1, 'p'))), '3.4.2'),
]),
]
# two atoms used above that are not ordinary terms
_typ, _tx = typ, tx
def typ(t, sl, env):
    if t == 'BULLET': return 't'
    if isinstance(t, tuple) and t[0] == 'dom': need(sl[t[1]], 'F', 'dom'); return 't'
    return _typ(t, sl, env)
def tx(t, p=0):
    if t == 'BULLET': return r'[\,\mid\bullet]'
    if isinstance(t, tuple) and t[0] == 'dom': return r'\dom{\slot{%d}}' % t[1]
    return _tx(t, p)

bad = n = 0; out = [r'% generated by grammar.py; do not edit', r'\begin{longtable}{@{}l@{\ \ }>{\raggedright\arraybackslash}p{0.40\linewidth}@{\ }>{$}l<{$}@{\ \ }r@{}}']
for title, rules in G:
    out.append(r'\multicolumn{4}{@{}l}{\textit{%s}}\\*' % title)
    for left, right, sem, src in rules:
        n += 1
        try:
            forms = [f.strip() for f in right.split(';')]; ref = None
            for f in forms:                       # every phrasing must fit the one meaning
                sl = {int(i): ty(CAT[c]) for _, c, i in re.findall(r'<(new-)?(\w+):(\d)>', f)}
                need(typ(sem, sl, {}), ty(CAT[left]), left)
        except Exception as ex:
            bad += 1; print('BAD G%d %s -> %s: %r' % (n, left, right, ex)); continue
        s = r'\srco' if src == O else r'\srcb{%s}' % src
        out.append(r'\rl{G%d} & $%s\to$ %s & %s & %s\\' % (n, cat(left), r' \alt '.join(rhs(f) for f in forms), tx(sem), s))
out.append(r'\end{longtable}')
print(n, 'rules,', bad, 'bad')
if bad: sys.exit(1)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'grammar.tex'), 'w').write('\n'.join(out) + '\n')
