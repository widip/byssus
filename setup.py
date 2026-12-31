"""Two things that pyproject.toml can't do.

Systems such as Ubuntu 22.04, whose pip uses an old setuptools, read this file and not pyproject.toml, and would install an empty package named UNKNOWN.
And PyPI shows the README away from its repository, so there the links and pictures need whole addresses."""
import re
import sys
from pathlib import Path

import setuptools

if int(setuptools.__version__.split('.')[0]) < 77:
    sys.exit('The pip of this system can only install byssus in an environment. Make one and install there:\n'
             '    python3 -m venv .venv && . .venv/bin/activate && pip install .')
here = Path(__file__).resolve().parent
tag = 'pypi-rc1'                 # there is no release 1.0.0rc1 on GitHub: the links go to this branch
text = (here / 'README.md').read_text(encoding='utf-8')
text = re.sub(r'(!\[[^]]*\]\()(?!https?:|#)', rf'\1https://raw.githubusercontent.com/widip/byssus/{tag}/', text)
text = re.sub(r'(\]\()(?!https?:|#)', rf'\1https://github.com/widip/byssus/blob/{tag}/', text)
setuptools.setup(long_description=text, long_description_content_type='text/markdown')
