export const INTENT_LOG = '.inductive/agent/requirements.json'


export const join = (dir: string, name: string): string => `${dir.replace(/\/+$/, '')}/${name}`

export const parentOf = (dir: string): string => {
  const cut = dir.replace(/\/+$/, '').lastIndexOf('/')

  return cut <= 0 ? '/' : dir.slice(0, cut)
}

export const relativeTo = (root: string, path: string): string => {
  if (path === root) return '.'

  return path.startsWith(`${root}/`) ? path.slice(root.length + 1) : path
}

export const resolvePath = (root: string, path: string): string =>
  path.startsWith('/') ? path.replace(/\/+$/, '') : join(root, path.replace(/^\.\/|\/+$/g, ''))

export const cleanError = (text: string): string =>
  text
    .trim()
    .replace(/^specgen: error: /, '')
    .split('\n')
    .slice(0, 6)
    .join('\n')
