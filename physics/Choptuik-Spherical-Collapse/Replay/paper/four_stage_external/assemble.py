"""Collect the six supplements and integrate them with the main article."""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCES = dict(graph='stage3_graph', transfer='stage4_transfer', trapping='stage4_trapping',
               mass='stage4_mass', dispersion='stage4_dispersion', cauchy='global_cauchy')
EDITS = json.loads((HERE / 'supplement_edits.json').read_text(encoding='utf-8'))


def assemble(key, dirname):
    root = HERE.parent / dirname
    def expand(name):
        text = (root / (name + '.tex')).read_text()
        return re.sub(r'\\input\{([^}]+)\}', lambda m: expand(m[1]), text)
    text = expand(dirname.replace('_', '-'))
    text = text.split(r'\medskip\hrule\medskip', 1)[1].split(r'\end{document}')[0]
    text = text.replace(r'\appendix', '')
    # Local typographical changes for the integrated volume.
    # Use the paper's byline for self-citations in the integrated supplements.
    text = text.replace(r'Choptuik project, \emph{', r'\paperauthor, \emph{')
    text = text.replace('In particular every past-inextendible causal curve from the',
                        'Every past-inextendible causal curve from the')
    text = text.replace(r'Proposition~\ref{prop:physical-flow} and Corollary~\ref{cor:optical-event}',
                        r'Prop.~\ref{prop:physical-flow}, Cor.~\ref{cor:optical-event}')
    text = re.sub(r'\{(\w)\\choose (\w)\}', r'\\binom{\1}{\2}', text)
    def namespace(m):
        args = ','.join(key + ':' + k.strip() for k in m[2].split(','))
        return m[1] + '{' + args + '}'
    text = re.sub(r'(\\(?:label|ref|eqref|pageref|bibitem|cite)(?:\[[^]]*\])?)\{([^{}]+)\}', namespace, text)
    # Apply editorial changes after prefixing local references so links can also
    # point to the main text or a different supplement. Keep audited files intact.
    for original, replacement in EDITS[key]:
        if text.count(original) != 1:
            raise ValueError(f'{key}: expected one occurrence of {original[:70]!r}')
        text = text.replace(original, replacement)
    return '% Collected by assemble.py from paper/' + dirname + '/.\n' + text.strip() + '\n'


if __name__ == '__main__':
    dest = HERE / 'supplements'
    dest.mkdir(exist_ok=True)
    for key, dirname in SOURCES.items():
        (dest / (key + '.tex')).write_text(assemble(key, dirname))
